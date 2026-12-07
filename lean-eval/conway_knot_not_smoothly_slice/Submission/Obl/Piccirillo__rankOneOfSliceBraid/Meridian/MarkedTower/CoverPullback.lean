-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CoverPullback.lean.
-- Adapted from o150/x0392 at 715ed45, CoverPullback.lean.
import Submission.Lib.LiftedPolyhedra

open Set Function Topology
open Submission.Lib.LiftedPolyhedra

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Pull a covering map back across an arbitrary continuous map. -/
theorem pullback_is_covering {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] {π : E → Y} (cov : IsCoveringMap π) (f : C(X,Y)) :
    let B := {z : X × E | f z.1 = π z.2}
    IsCoveringMap (fun z : B => z.val.1) := by
  let B := {z : X × E | f z.1 = π z.2}
  let p (z : B) := z.val.1
  change IsCoveringMap p
  intro x
  obtain ⟨disc,U,hx,op,opu,tr,project⟩ := cov (f x)
  let V := f ⁻¹' U
  let D := p ⁻¹' V
  let I := π ⁻¹' {f x}
  let base (z : D) : V := ⟨p z.val,z.property⟩
  let entry (z : D) : π ⁻¹' U := ⟨z.val.val.2,by
    change π z.val.val.2 ∈ U
    rw [← (show f z.val.val.1 = π z.val.val.2 from z.val.property)]
    exact z.property⟩
  let value (z : V × I) : U := ⟨f z.1.val,z.1.property⟩
  let back (z : V × I) := tr.symm (value z,z.2)
  have key (z : V × I) : π (back z).val = f z.1.val :=
    (project (back z)).symm.trans (congrArg (fun z : U × I => z.1.val) (tr.apply_symm_apply _))
  let fw (z : D) := (base z,(tr (entry z)).2)
  let bw (z : V × I) : D := ⟨⟨(z.1.val,(back z).val),(key z).symm⟩,z.1.property⟩
  have cb : Continuous base :=
    ((continuous_subtype_val.fst).comp continuous_subtype_val).subtype_mk _
  have ce : Continuous entry :=
    ((continuous_subtype_val.snd).comp continuous_subtype_val).subtype_mk _
  have cv : Continuous value := (f.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have ck : Continuous back := tr.symm.continuous.comp (cv.prodMk continuous_snd)
  have cfw : Continuous fw := cb.prodMk (tr.continuous.snd.comp ce)
  have cbw : Continuous bw :=
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp ck)).subtype_mk _).subtype_mk _
  have lr (z : D) : bw (fw z) = z := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change (tr.symm (value (fw z),(tr (entry z)).2)).val = (entry z).val
    have fst : value (fw z) = (tr (entry z)).1 := Subtype.ext (z.val.property.trans (project (entry z)).symm)
    rw [fst,Prod.mk.eta,tr.symm_apply_apply]
  have rl (z : V × I) : fw (bw z) = z := by
    refine Prod.ext ?_ ?_
    · rfl
    change (tr (back z)).2 = z.2
    exact congrArg Prod.snd (tr.apply_symm_apply (value z,z.2))
  have even : IsEvenlyCovered p x I := ⟨disc,V,hx,op.preimage f.continuous,
    (op.preimage f.continuous).preimage continuous_subtype_val.fst,
    ⟨⟨fw,bw,lr,rl⟩,cfw,cbw⟩,fun _ => rfl⟩
  exact even.to_isEvenlyCovered_preimage

/-- When all double covers of X split, every map from X lifts to any
double cover of its codomain. -/
theorem lift_to_double_cover {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] (split : DoubleCoverSections X) (f : C(X,Y))
    {π : E → Y} (cov : IsCoveringMap π) (deg : ∀ y, Nat.card (π ⁻¹' {y}) = 2) :
    ∃ u : C(X,E), ∀ x, π (u x) = f x := by
  let B := {z : X × E | f z.1 = π z.2}
  let p (z : B) := z.val.1
  have degree (x : X) : Nat.card (p ⁻¹' {x}) = 2 := by
    let eqv : (p ⁻¹' {x}) ≃ (π ⁻¹' {f x}) := {
      toFun := fun z => ⟨z.val.val.2,z.val.property.symm.trans (congrArg f z.property)⟩
      invFun := fun z => ⟨⟨(x,z.val),z.property.symm⟩,rfl⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext (Eq.symm z.property) rfl))
      right_inv := fun _ => rfl }
    exact (Nat.card_congr eqv).trans (deg _)
  obtain ⟨s,cs,sec⟩ := split B p (pullback_is_covering cov f) degree
  exact ⟨⟨fun x => (s x).val.2,continuous_subtype_val.snd.comp cs⟩,
    fun x => (s x).property.symm.trans (congrArg f (sec x))⟩

/-- The splitting property for double covers passes to homotopy retracts. -/
theorem double_covers_of_domination {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (split : DoubleCoverSections X) (r : C(X,Y)) (i : C(Y,X))
    (hi : (r.comp i).Homotopic (ContinuousMap.id Y)) : DoubleCoverSections Y := by
  intro E _ π cov deg
  obtain ⟨s,hs⟩ := lift_to_double_cover split r cov deg
  obtain ⟨H⟩ := hi
  let u := s.comp i
  have start (y) : H (0,y) = π (u y) := (H.apply_zero y).trans (hs _).symm
  let K := cov.liftHomotopy H.toContinuousMap u start
  refine ⟨fun y => K (1,y),K.continuous.comp (continuous_const.prodMk continuous_id),fun y => ?_⟩
  exact (congr_fun (cov.liftHomotopy_lifts H.toContinuousMap u start) (1,y)).trans (H.apply_one y)

theorem double_covers_of_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (split : DoubleCoverSections X) : DoubleCoverSections Y :=
  double_covers_of_domination split e.toFun e.invFun e.right_inv

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
