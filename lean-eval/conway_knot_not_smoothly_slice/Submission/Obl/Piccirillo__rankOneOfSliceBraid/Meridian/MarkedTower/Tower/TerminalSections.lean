-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Tower/TerminalSections.lean.
-- Adapted from o150/x0392 at 715ed45, Tower/TerminalSections.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower.DiskTower
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalTrim

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower

private theorem covering_space_hausdorff {B E : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] {p : E → B} (cov : IsCoveringMap p) : T2Space E := by
  constructor
  intro a b ne
  by_cases eq : p a = p b
  · exact cov.isSeparatedMap a b eq ne
  · obtain ⟨U,V,ou,ov,au,bv,dis⟩ := t2_separation eq
    exact ⟨_,_,ou.preimage cov.continuous,ov.preimage cov.continuous,au,bv,dis.preimage p⟩

private theorem two_sheets_of_card {E B : Type*} (p : E → B)
    (deg : ∀ z, Nat.card (p ⁻¹' {z}) = 2) (z : B) : Nonempty (Fin 2 ≃ ↥(p ⁻¹' {z})) := by
  let _ : Finite (p ⁻¹' {z}) := Nat.finite_of_card_ne_zero (by rw [deg]; decide)
  let _ : Fintype (p ⁻¹' {z}) := Fintype.ofFinite _
  exact ⟨(Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,deg])).symm⟩

/-- At the end of the actual finite tower every double cover splits over
any open neighborhood homotopy equivalent to the lifted disk by inclusion. -/
theorem finite_tower_with_sections {X ι : Type} [TopologicalSpace X] [Fintype ι]
    [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {f : C(X,R3)}
    (F : ConvexFaceCover ι f) (initial : LiftedDisk f) :
    ∃ L : LiftedDisk f, Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) initial L ∧
      ∀ N : Set L.ambient, IsOpen N → range L.disk ⊆ N →
        (∃ e : ContinuousMap.HomotopyEquiv (range L.disk) N, ∀ z, (e z).val = z.val) →
        DoubleCoverSections N := by
  classical
  obtain ⟨L,chain,terminal⟩ := terminal_disk_tower_of_rigid F.toRigid initial (fun _ _ => True)
  refine ⟨L,chain,?_⟩
  let _ := L.hausdorff
  rintro N op sub ⟨e,fix⟩ E _ p cov deg
  let _ := covering_space_hausdorff cov
  let g : C(X,N) := ⟨fun x => ⟨L.disk x,sub (mem_range_self x)⟩,L.disk.continuous.subtype_mk _⟩
  let a := Classical.arbitrary X
  have two := two_sheets_of_card p deg
  obtain ⟨fib⟩ := two (g a)
  obtain ⟨k,⟨_,hk⟩,_⟩ :=
    cov.existsUnique_continuousMap_lifts g a (fib 0).val (fib 0).property
  let S : DoubleCoverStep L := {
    neighborhood := N, openNeighborhood := op, contains := sub, space := TopCat.of E,
    hausdorff := inferInstanceAs (T2Space E), cover := ⟨p,cov.continuous⟩, covering := cov,
    twoSheets := two, lift := k, commutes := fun x => congrArg Subtype.val (congrFun hk x) }
  obtain ⟨σ,_,hσ⟩ := terminal S trivial
  have lifts (z : range L.disk) : p (σ z) = e z := Subtype.ext ((hσ z).trans (fix z).symm)
  obtain ⟨H⟩ := e.right_inv
  let u := σ.comp e.invFun
  have start (z) : H (0,z) = p (u z) := (H.apply_zero z).trans (lifts (e.invFun z)).symm
  let G := cov.liftHomotopy H.toContinuousMap u start
  refine ⟨fun z => G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id),fun z => ?_⟩
  exact (congrFun (cov.liftHomotopy_lifts H.toContinuousMap u start) (1,z)).trans (H.apply_one z)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower
