-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CompactLifts.lean.
-- Adapted from o150/x0392 at 715ed45, CompactLifts.lean.
import Mathlib

open Set Function Filter Topology

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- A small family of perturbations of a map on a compact space lifts through a local
homeomorphism, starting at a prescribed lift. Wherever the projected map keeps its old
value, the lift retains the old value as well. -/
theorem lift_near_compact_map {X Y Z T : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] [TopologicalSpace T]
    (q : Y → Z) (hq : IsLocalHomeomorph q) (f : X → Y) (cf : Continuous f)
    (b : T) (g : T × X → Z) (cg : Continuous g) (start : ∀ x, g (b,x) = q (f x)) :
    ∃ U : Set T, IsOpen U ∧ b ∈ U ∧ ∃ F : T × X → Y, ContinuousOn F (U ×ˢ univ) ∧
      ∀ t ∈ U, ∀ x, q (F (t,x)) = g (t,x) ∧ (g (t,x) = q (f x) → F (t,x) = f x) := by
  classical
  by_cases nx : Nonempty X
  case neg =>
    have : IsEmpty X := not_nonempty_iff.mp nx
    exact ⟨univ,isOpen_univ,trivial,fun p => f p.2,(cf.comp continuous_snd).continuousOn,
      fun _ _ x => isEmptyElim x⟩
  have : Nonempty (X × Y) := nx.map (fun x => (x,f x))
  let π (p : X × Y) := (p.1,q p.2)
  let S := range (fun x : X => (x,f x))
  have cs : IsCompact S := isCompact_range (continuous_id.prodMk cf)
  have piLoc : IsLocalHomeomorph π := by
    rintro ⟨x,y⟩
    obtain ⟨e,hy,eq⟩ := hq y
    exact ⟨(OpenPartialHomeomorph.refl X).prod e,⟨trivial,hy⟩,funext fun p =>
      Prod.ext rfl (congrFun eq p.2)⟩
  have inj : InjOn π S := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    have : x = y := congrArg Prod.fst he
    subst y
    rfl
  obtain ⟨V,ov,sv,iv⟩ := inj.exists_isOpen_superset cs (fun _ _ => piLoc.continuous.continuousAt)
    (fun x _ => isLocallyInjective_iff_nhds.mp piLoc.isLocallyInjective x)
  let π' := V.domRestrict π
  have op : IsOpenMap π' := piLoc.isOpenMap.comp ov.isOpenEmbedding_subtypeVal.isOpenMap
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict iv.toPartialEquiv piLoc.continuous.continuousOn op ov
  let u (p : T × X) := (p.2,g p)
  have cu : Continuous u := continuous_snd.prodMk cg
  have has (x : X) : (x,q (f x)) ∈ e.target := e.map_source (sv ⟨x,rfl⟩)
  obtain ⟨U,W,oU,_,bU,xW,uw⟩ := generalized_tube_lemma (isCompact_singleton (x := b))
    (isCompact_univ (X := X)) (e.open_target.preimage cu) (by
      rintro ⟨t,x⟩ ⟨ht,_⟩
      have htb : t = b := ht
      change (x,g (t,x)) ∈ e.target
      rw [htb,start]; exact has x)
  have target (t : T) (ht : t ∈ U) (x : X) : u (t,x) ∈ e.target := uw ⟨ht,xW trivial⟩
  refine ⟨U,oU,bU rfl,fun p => (e.symm (u p)).2,?_,?_⟩
  · have maps : MapsTo u (U ×ˢ (univ : Set X)) e.target := fun p hp => target _ hp.1 _
    exact (e.symm.continuousOn.comp cu.continuousOn maps).snd
  · intro t ht x
    have back : π (e.symm (u (t,x))) = u (t,x) := e.right_inv (target t ht x)
    refine ⟨congrArg Prod.snd back,fun he => ?_⟩
    have eq : u (t,x) = e (x,f x) := Prod.ext rfl he
    exact congrArg Prod.snd ((congrArg e.symm eq).trans (e.left_inv (sv ⟨x,rfl⟩)))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
