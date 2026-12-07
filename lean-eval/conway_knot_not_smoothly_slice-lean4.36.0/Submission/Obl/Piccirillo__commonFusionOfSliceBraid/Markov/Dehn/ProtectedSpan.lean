import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.TowerSpans
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.DoublePoints

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent

/-- Constraints for relative general position. The marked compact set covers
every physical wall contact. Any perturbation obeying the open graph
constraint and fixing that set stays in the prescribed side. -/
structure ProtectedSpan {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {L : LiftedDisk (A.flatDisk.restrict D)} (S : DoubleCoverStep L) (W : Set L.ambient) where
  carrier : Set S.space
  chart : D ≃ₜ carrier
  mark : Set D
  compactMark : IsCompact mark
  rim : ∀ x : D, x.val ∈ frontier B → x ∈ interior mark
  fixed : ∀ x : D, x.val ∈ frontier B → (chart x).val = S.lift x
  clean : ∀ x ∈ mark, ∀ y : D, S.down (chart x).val = S.down (chart y).val → x = y
  allowed : Set (D × S.space)
  openAllowed : IsOpen allowed
  graph : ∀ x : D, (x,(chart x).val) ∈ allowed
  placement : ∀ (g : D → S.space), (∀ x : D, (x,g x) ∈ allowed) → (∀ x ∈ mark, g x = (chart x).val) →
    ∀ x : D, S.down (g x) ∈ W ∧ S.next.projection (g x) ∈ A.side ∧
      (S.next.projection (g x) ∈ frontier A.side → x ∈ interior mark)
  formulas : ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x : D, ∃ M ∈ F, S.next.projection (chart x).val = M x.val

theorem protected_upper_disk {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h} (hd : IsCompact D)
    {L : LiftedDisk (A.flatDisk.restrict D)} (S : DoubleCoverStep L) (upper : SpansNear A S.next)
    {W : Set L.ambient} (ow : IsOpen W) (inside : range L.disk ⊆ W) : Nonempty (ProtectedSpan S W) := by
  let := S.hausdorff
  let := L.hausdorff
  let := isCompact_iff_compactSpace.mp hd
  obtain ⟨V,ov,rangeV,sep⟩ := A.wall_clearance hd S.next
  obtain ⟨P,e₀,inc,fix,form⟩ := upper (V ∩ S.down ⁻¹' W) (ov.inter (ow.preimage S.down.continuous)) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨rangeV (mem_range_self x),?_⟩
    change (S.cover (S.lift x)).val ∈ W
    rw [S.commutes]
    exact inside (mem_range_self x))
  let P' : Set S.space := P
  let e : D ≃ₜ P' := e₀
  let f (x : D) : S.space := (e x).val
  let q := S.next.projection
  have cf : Continuous f := continuous_subtype_val.comp e.continuous
  have fi : Injective f := Subtype.val_injective.comp e.injective
  have side (x : D) : q (f x) ∈ A.side := (inc (e x).property).2
  let H : Set D := (q ∘ f) ⁻¹' frontier A.side
  have co : IsCompact H := (isClosed_frontier.preimage (q.continuous.comp cf)).isCompact
  have dl : IsLocalHomeomorph S.down := S.openNeighborhood.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    S.covering.isLocalHomeomorph
  obtain ⟨O,oo,into,unique⟩ := Source.clean_neighborhood (S.down ∘ f) (S.down.continuous.comp cf)
    (dl.isLocallyInjective.comp_right cf fi) (rim := H) (by
      intro x hx y eq
      apply fi
      exact sep _ (inc (e x).property).1.1 _ (inc (e y).property).1.1 hx (congrArg L.projection eq))
  obtain ⟨N,opened,hn,closedIn⟩ := co.exists_isOpen_closure_subset (oo.mem_nhdsSet.mpr into)
  let R := closure N
  have cover : H ⊆ interior R := hn.trans (interior_maximal subset_closure opened)
  let G : Set (D × S.space) := (univ ×ˢ (S.down ⁻¹' W)) ∩
    ((interior R ×ˢ univ) ∪ (univ ×ˢ (q ⁻¹' interior A.side)))
  have can (x : D) : x ∈ interior R ∨ q (f x) ∈ interior A.side := by
    by_cases hit : x ∈ H
    · exact Or.inl (cover hit)
    · apply Or.inr
      by_contra off
      exact hit ⟨subset_closure (side x),off⟩
  refine ⟨⟨P,e,R,isClosed_closure.isCompact,?_,fix,fun x hx => unique x (closedIn hx),G,?_,?_,?_,form⟩⟩
  · intro x hx
    apply cover
    change S.next.projection (e₀ x).val ∈ frontier A.side
    rw [fix x hx,S.next.projects]
    exact (A.onWall x.val x.property).mpr hx
  · exact (isOpen_univ.prod (ow.preimage S.down.continuous)).inter
      ((isOpen_interior.prod isOpen_univ).union (isOpen_univ.prod (isOpen_interior.preimage q.continuous)))
  · intro x
    exact ⟨⟨mem_univ _,(inc (e x).property).1.2⟩,(can x).imp (fun h => ⟨h,mem_univ _⟩) (fun h => ⟨mem_univ _,h⟩)⟩
  · intro g cg stationary x
    have hx := cg x
    refine ⟨hx.1.2,?_⟩
    rcases hx.2 with hx|hx
    · exact ⟨stationary x (interior_subset hx.1) ▸ side x,fun _ => hx.1⟩
    · exact ⟨interior_subset hx.2,fun hit => (hit.2 hx.2).elim⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
