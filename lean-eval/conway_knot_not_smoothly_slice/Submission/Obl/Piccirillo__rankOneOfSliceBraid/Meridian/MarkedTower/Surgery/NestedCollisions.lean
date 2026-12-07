-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/NestedCollisions.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/NestedCollisions.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/NestedCollisions.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.NestedReplacement

/-! Ordered double points after excising a nested annulus. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open scoped Classical

noncomputable section

variable {Z : Type*} [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.clopen_components_injective, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Complexity.lean:24-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Complexity.lean.
--   where it stands there: namespace Submission.Obl.hs_neat_normal_disk_circle_reduction | open Set Topology | variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
/-- Inclusion of a clopen set is injective on connected components. -/
theorem clopen_components_injective {U : Set Z} (hU : IsClopen U) :
    Function.Injective (continuous_subtype_val : Continuous ((↑) : U → Z)).connectedComponentsMap := by
  have heq (x : U) : Subtype.val '' connectedComponent x = connectedComponent (x : Z) := by
    rw [← connectedComponentIn_eq_image x.property, hU.connectedComponentIn_eq x.property]
  intro c d hcd
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  rw [ConnectedComponents.coe_eq_coe]
  apply Set.image_injective.mpr Subtype.val_injective
  rw [heq, heq]
  exact ConnectedComponents.coe_eq_coe.mp hcd

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.clopen_components_not_surjective, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Complexity.lean:37-47, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Complexity.lean.
--   where it stands there: namespace Submission.Obl.hs_neat_normal_disk_circle_reduction | open Set Topology | variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
/-- Omitting a point of a clopen complement omits its entire component. -/
theorem clopen_components_not_surjective {U : Set Z} (hU : IsClopen U) (hne : U ≠ univ) :
    ¬ Function.Surjective
      (continuous_subtype_val : Continuous ((↑) : U → Z)).connectedComponentsMap := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ U := not_forall.mp (fun h => hne (eq_univ_of_forall h))
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj (ConnectedComponents.mk z)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hxz : connectedComponent (x : Z) = connectedComponent z :=
    ConnectedComponents.coe_eq_coe.mp hc
  exact hz (hU.connectedComponent_subset x.property (hxz.symm ▸ mem_connectedComponent))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.card_components_clopen_lt, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Complexity.lean:49-60, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Complexity.lean.
--   where it stands there: namespace Submission.Obl.hs_neat_normal_disk_circle_reduction | open Set Topology | variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
/-- A proper clopen subset of a space with finitely many components has
strictly fewer connected components. -/
theorem card_components_clopen_lt [Finite (ConnectedComponents Z)]
    {U : Set Z} (hU : IsClopen U) (hne : U ≠ univ) :
    Nat.card (ConnectedComponents U) < Nat.card (ConnectedComponents Z) := by
  let f := (continuous_subtype_val : Continuous ((↑) : U → Z)).connectedComponentsMap
  have hi : Function.Injective f := clopen_components_injective hU
  have : Finite (ConnectedComponents U) := Finite.of_injective f hi
  let := Fintype.ofFinite (ConnectedComponents U)
  let := Fintype.ofFinite (ConnectedComponents Z)
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_not_surjective f hi (clopen_components_not_surjective hU hne)

/-- Transport the strict decrease and finiteness through an identification
of the new double locus with a proper clopen subset of the old one. -/
theorem components_of_clopen_homeomorph {W : Type*} [TopologicalSpace W]
    [Finite (ConnectedComponents Z)] {T : Set Z} (h : W ≃ₜ T)
    (clopen : IsClopen T) (proper : T ≠ univ) :
    Finite (ConnectedComponents W) ∧ Nat.card (ConnectedComponents W) < Nat.card (ConnectedComponents Z) := by
  let equivalence : ConnectedComponents W ≃ ConnectedComponents T := {
    toFun := h.continuous.connectedComponentsMap
    invFun := h.symm.continuous.connectedComponentsMap
    left_inv := by
      intro x
      obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe x
      exact congrArg ConnectedComponents.mk (h.symm_apply_apply u)
    right_inv := by
      intro x
      obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe x
      exact congrArg ConnectedComponents.mk (h.apply_symm_apply u) }
  have inj := (clopen_components_injective clopen).comp equivalence.injective
  exact ⟨Finite.of_injective _ inj, (Nat.card_congr equivalence) ▸ card_components_clopen_lt clopen proper⟩

variable {X Y : Type*} [TopologicalSpace X] {A B : Set X}

/-- Both orderings of every pair with equal image and distinct parameters. -/
def orderedDoubles (f : X → Y) : Set (X × X) := {p | p.1 ≠ p.2 ∧ f p.1 = f p.2}

/-- Parameters still in use after the annulus has been removed. -/
def retainedParameters (A B : Set X) : Set X := A ∪ Bᶜ

def cutEquiv (e : B ≃ₜ A) (nested : A ⊆ B) : X ≃ retainedParameters A B :=
  Equiv.ofBijective (fun x => ⟨cutParameter e x, by rw [retainedParameters, ← cut_range e e.surjective]; exact mem_range_self x⟩)
    ⟨fun _ _ eq => cut_injective e e.injective nested (congrArg Subtype.val eq),
     fun x => by
       have hr : x.val ∈ range (cutParameter e) := by rw [cut_range e e.surjective]; exact x.property
       obtain ⟨y,hy⟩ := hr
       exact ⟨y,Subtype.ext hy⟩⟩

@[simp] theorem cutEquiv_val (e : B ≃ₜ A) (nested : A ⊆ B) (x : X) :
    (cutEquiv e nested x).val = cutParameter e x := rfl

/-- In the retained space the two parts are clopen and can be pulled back
continuously, including all points of the retained inner rim. -/
theorem continuous_uncut (e : B ≃ₜ A) (cA : IsClosed A) (nested : A ⊆ interior B) :
    Continuous (cutEquiv e (nested.trans interior_subset)).symm := by
  let q := cutEquiv e (nested.trans interior_subset)
  let U : Set (retainedParameters A B) := Subtype.val ⁻¹' A
  have cU : IsClopen U := by
    have eq : U = Subtype.val ⁻¹' interior B := by
      ext x
      exact ⟨fun hx => nested hx, fun hx => x.property.elim id (fun h => (h (interior_subset hx)).elim)⟩
    exact ⟨cA.preimage continuous_subtype_val, eq ▸ isOpen_interior.preimage continuous_subtype_val⟩
  have inside : ContinuousOn q.symm U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let g (x : U) : A := ⟨x.val.val,x.property⟩
    have cg : Continuous g := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply ((continuous_subtype_val.comp e.symm.continuous).comp cg).congr
    intro x
    apply q.injective
    apply Subtype.ext
    change (q (e.symm (g x)).val).val = (q (q.symm x.val)).val
    rw [q.apply_symm_apply]
    exact (cut_inside e (e.symm (g x))).trans (congrArg Subtype.val (e.apply_symm_apply (g x)))
  have outside : ContinuousOn q.symm Uᶜ := by
    apply continuous_subtype_val.continuousOn.congr
    intro x hx
    apply q.injective
    rw [q.apply_symm_apply]
    exact Subtype.ext (cut_outside e (x.property.resolve_left hx)).symm
  exact continuousOn_univ.mp ((union_compl_self U) ▸
    inside.union_of_isClosed outside cU.isClosed cU.isOpen.isClosed_compl)

def retainedDoubles (f : X → Y) (A B : Set X) : Set (orderedDoubles f) :=
  {p | p.val.1 ∈ retainedParameters A B ∧ p.val.2 ∈ retainedParameters A B}

/-- Off the deleted rim the change of parameters carries the entire new
ordered double locus homeomorphically onto the retained part of the old one. -/
def homeomorphRetainedDoubles (e : B ≃ₜ A) (cA : IsClosed A) (cB : IsClosed B)
    (nested : A ⊆ interior B) (f : X → Y)
    (fiber : ∀ x : B, x.val ∈ frontier B → ∀ y, f y = f (e x).val → y = x.val ∨ y = (e x).val) :
    orderedDoubles (f ∘ cutParameter e) ≃ₜ retainedDoubles f A B := by
  let q := cutEquiv e (nested.trans interior_subset)
  let g (p : orderedDoubles (f ∘ cutParameter e)) : retainedDoubles f A B :=
    ⟨⟨((q p.val.1).val,(q p.val.2).val),
      fun eq => p.property.1 (q.injective (Subtype.ext eq)),p.property.2⟩,
      (q p.val.1).property,(q p.val.2).property⟩
  let first (p : retainedDoubles f A B) : retainedParameters A B := ⟨p.val.val.1,p.property.1⟩
  let second (p : retainedDoubles f A B) : retainedParameters A B := ⟨p.val.val.2,p.property.2⟩
  let k (p : retainedDoubles f A B) : orderedDoubles (f ∘ cutParameter e) :=
    ⟨(q.symm (first p),q.symm (second p)),fun eq => p.val.property.1
      (congrArg Subtype.val (q.symm.injective eq)),by
      change f (q (q.symm (first p))).val = f (q (q.symm (second p))).val
      simpa only [q.apply_symm_apply] using p.val.property.2⟩
  refine {
    toFun := g
    invFun := k
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro p
    exact Subtype.ext (Prod.ext (q.symm_apply_apply _) (q.symm_apply_apply _))
  · intro p
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (q.apply_symm_apply (first p)))
      (congrArg Subtype.val (q.apply_symm_apply (second p)))))
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply continuous_iff_continuousAt.mpr <;> intro p
    · have off (h : p.val.1 ∈ frontier B) : False :=
        p.property.1 (singleton_over_cut_rim e f nested fiber ⟨_,cB.frontier_subset h⟩ h p.property.2.symm).symm
      have c : ContinuousAt (fun z : orderedDoubles (f ∘ cutParameter e) => z.val.1) p :=
        (continuous_fst.comp continuous_subtype_val).continuousAt
      have h := ContinuousAt.comp (f := fun z : orderedDoubles (f ∘ cutParameter e) => z.val.1)
        (continuousAt_cut_off_rim e cB off) c
      exact h
    · have off (h : p.val.2 ∈ frontier B) : False :=
        p.property.1 (singleton_over_cut_rim e f nested fiber ⟨_,cB.frontier_subset h⟩ h p.property.2)
      have c : ContinuousAt (fun z : orderedDoubles (f ∘ cutParameter e) => z.val.2) p :=
        (continuous_snd.comp continuous_subtype_val).continuousAt
      have h := ContinuousAt.comp (f := fun z : orderedDoubles (f ∘ cutParameter e) => z.val.2)
        (continuousAt_cut_off_rim e cB off) c
      exact h
  · have cc := continuous_uncut e cA nested
    have cv : Continuous (fun p : retainedDoubles f A B => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((cc.comp ((continuous_fst.comp cv).subtype_mk _)).prodMk
      (cc.comp ((continuous_snd.comp cv).subtype_mk _))).subtype_mk _

/-- The double points over the outer rim consist of the two ordered copies
of its image curve when the old fibres along the curve have size two. -/
def outerRimDoubles (f : X → Y) (B : Set X) : Set (orderedDoubles f) :=
  {p | p.val.1 ∈ frontier B ∨ p.val.2 ∈ frontier B}

theorem retainedDoubles_clopen (f : X → Y) (cA : IsClosed A) (cB : IsClosed B)
    (nested : A ⊆ interior B) (isolated : IsOpen (outerRimDoubles f B))
    (paired : ∀ p : orderedDoubles f, p.val.1 ∈ frontier A ∨ p.val.2 ∈ frontier A →
      p ∈ outerRimDoubles f B) : IsClopen (retainedDoubles f A B) := by
  have c1 : Continuous (fun p : orderedDoubles f => p.val.1) := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous (fun p : orderedDoubles f => p.val.2) := continuous_snd.comp continuous_subtype_val
  have off {x : X} (h : x ∈ retainedParameters A B) : x ∉ frontier B :=
    fun bad => h.elim (fun ha => bad.2 (nested ha)) (fun hb => hb (cB.frontier_subset bad))
  have away {p : orderedDoubles f} (hp : p ∈ retainedDoubles f A B) :
      p ∉ outerRimDoubles f B := fun h => h.elim (off hp.1) (off hp.2)
  let U := interior A ∪ Bᶜ
  let V := interior B ∩ Aᶜ
  have inU {x : X} (kept : x ∈ retainedParameters A B) (rim : x ∉ frontier A) : x ∈ U :=
    kept.imp (fun ha => by_contra fun h => rim ⟨subset_closure ha,h⟩) id
  have subU : U ⊆ retainedParameters A B := union_subset_union_left _ interior_subset
  have eqOpen : retainedDoubles f A B = {p | p.val.1 ∈ U} ∩ {p | p.val.2 ∈ U} := by
    ext p
    exact ⟨fun hp => ⟨inU hp.1 (fun bad => away hp (paired p (Or.inl bad))),
      inU hp.2 (fun bad => away hp (paired p (Or.inr bad)))⟩,fun hp => ⟨subU hp.1,subU hp.2⟩⟩
  have missing {x : X} (hk : x ∉ retainedParameters A B) (rim : x ∉ frontier B) : x ∈ V := by
    have inB : x ∈ B := by_contra (fun hb => hk (Or.inr hb))
    exact ⟨by_contra (fun h => rim ⟨subset_closure inB,h⟩),fun ha => hk (Or.inl ha)⟩
  have skip {x : X} (hv : x ∈ V) : x ∉ retainedParameters A B :=
    fun h => h.elim hv.2 (fun hb => hb (interior_subset hv.1))
  have eqComp : (retainedDoubles f A B)ᶜ =
      outerRimDoubles f B ∪ {p | p.val.1 ∈ V} ∪ {p | p.val.2 ∈ V} := by
    ext p
    constructor
    · intro hp
      by_cases rim : p ∈ outerRimDoubles f B
      · exact Or.inl (Or.inl rim)
      · by_cases keep : p.val.1 ∈ retainedParameters A B
        · exact Or.inr (missing (fun h => hp ⟨keep,h⟩) (fun h => rim (Or.inr h)))
        · exact Or.inl (Or.inr (missing keep (fun h => rim (Or.inl h))))
    · rintro ((h | h) | h) hp
      · exact away hp h
      · exact skip h hp.1
      · exact skip h hp.2
  have opU : IsOpen U := isOpen_interior.union cB.isOpen_compl
  have opV : IsOpen V := isOpen_interior.inter cA.isOpen_compl
  exact ⟨isOpen_compl_iff.mp (eqComp ▸ (isolated.union (opV.preimage c1)).union (opV.preimage c2)),
    eqOpen ▸ (opU.preimage c1).inter (opU.preimage c2)⟩

/-- The cardinal complexity strictly decreases. The marked pair can lie
among other double circles on both sides of the excised annulus. -/
theorem nested_cut_components (e : B ≃ₜ A) (cA : IsClosed A) (cB : IsClosed B)
    (nested : A ⊆ interior B) (f : X → Y) [Finite (ConnectedComponents (orderedDoubles f))]
    (fiber : ∀ x : B, x.val ∈ frontier B → ∀ y, f y = f (e x).val → y = x.val ∨ y = (e x).val)
    (isolate : IsOpen (outerRimDoubles f B)) (nonempty : (outerRimDoubles f B).Nonempty)
    (onto : ∀ x ∈ frontier A, ∃ y : B, y.val ∈ frontier B ∧ (e y).val = x) :
    Finite (ConnectedComponents (orderedDoubles (f ∘ cutParameter e))) ∧
    Nat.card (ConnectedComponents (orderedDoubles (f ∘ cutParameter e))) <
      Nat.card (ConnectedComponents (orderedDoubles f)) := by
  have paired (p : orderedDoubles f) (hx : p.val.1 ∈ frontier A ∨ p.val.2 ∈ frontier A) :
      p ∈ outerRimDoubles f B := by
    rcases hx with hx | hx
    · obtain ⟨y,hy,eq⟩ := onto _ hx
      rcases fiber y hy _ (p.property.2.symm.trans (congrArg f eq.symm)) with h | h
      · exact Or.inr (h ▸ hy)
      · exact (p.property.1 (h.trans eq).symm).elim
    · obtain ⟨y,hy,eq⟩ := onto _ hx
      rcases fiber y hy _ (p.property.2.trans (congrArg f eq.symm)) with h | h
      · exact Or.inl (h ▸ hy)
      · exact (p.property.1 (h.trans eq)).elim
  have proper : retainedDoubles f A B ≠ univ := by
    intro eq
    obtain ⟨p,hp⟩ := nonempty
    have kept : p ∈ retainedDoubles f A B := eq ▸ mem_univ _
    have off {x : X} (h : x ∈ retainedParameters A B) : x ∉ frontier B :=
      fun bad => h.elim (fun ha => bad.2 (nested ha)) (fun hb => hb (cB.frontier_subset bad))
    exact hp.elim (off kept.1) (off kept.2)
  exact components_of_clopen_homeomorph (homeomorphRetainedDoubles e cA cB nested f fiber)
    (retainedDoubles_clopen f cA cB nested isolate paired) proper

theorem fewer_doubles_after_nested_cut (e : B ≃ₜ A) (cA : IsClosed A) (cB : IsClosed B)
    (nested : A ⊆ interior B) (f : X → Y) [Finite (ConnectedComponents (orderedDoubles f))]
    (fiber : ∀ x : B, x.val ∈ frontier B → ∀ y, f y = f (e x).val → y = x.val ∨ y = (e x).val)
    (isolate : IsOpen (outerRimDoubles f B)) (nonempty : (outerRimDoubles f B).Nonempty)
    (onto : ∀ x ∈ frontier A, ∃ y : B, y.val ∈ frontier B ∧ (e y).val = x) :
    Nat.card (ConnectedComponents (orderedDoubles (f ∘ cutParameter e))) <
      Nat.card (ConnectedComponents (orderedDoubles f)) :=
  (nested_cut_components e cA cB nested f fiber isolate nonempty onto).2

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
