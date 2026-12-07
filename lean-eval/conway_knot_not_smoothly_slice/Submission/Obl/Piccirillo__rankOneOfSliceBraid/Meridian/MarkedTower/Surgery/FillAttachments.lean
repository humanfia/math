-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/FillAttachments.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/FillAttachments.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/FillAttachments.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.CapAttachments

/-! Fill the whole boundary-carrying disk by its finitely many reached planar regions. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.CapAttachments

open Set Function Topology
open AttachmentTree (Reached)

noncomputable section

variable {I E Y V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [AddCommGroup V] [Module ℝ V]
    (A : CapAttachments I E) (q : Y → V) (b : ∀ v, A.region v → Y)

/-- Finite ambient affine expressions for the physical coordinates of a map
on a specified source region. -/
def PhysicalFormulas {S : Set E} (f : S → Y) : Prop :=
  ∃ F : Finset (E →ᵃ[ℝ] V), ∀ x : S, ∃ L ∈ F, q (f x) = L x.val

/-- A filling carries every original coordinate back to its position in the
root disk. This condition lets matching physical seam values prove injectivity. -/
structure Filled (v : Option I) where
  map : A.cap v → Y
  continuous : Continuous map
  formulas : PhysicalFormulas q map
  agrees : ∀ x : A.region v, map (A.intoCap x) = b v x
  from_region : ∀ x : A.cap v, ∃ (w : Option I) (z : A.region w),
    Reached A.parent w ∧ map x = b w z ∧ A.position v x = A.position w (A.intoCap z)

variable {A q b}

def seamSource {v : Option I} (i : A.Child v) (x : A.socket i.val) (rim : x.val ∈ frontier (A.socket i.val)) :
    A.region v := ⟨x.val,by
      have atRim := A.socket_region i.val rim
      simpa only [i.property] using atRim⟩

def seamTarget (i : I) (x : A.socket i) (rim : x.val ∈ frontier (A.socket i)) : A.region (some i) :=
  ⟨(A.marking i x).val,A.outer_region _ (A.outer_rim i x rim)⟩

/-- Glue one closed region to the already filled copies of all its child caps. -/
theorem fill_one [Finite I] (v : Option I) (reached : Reached A.parent v)
    (cb : Continuous (b v)) (fb : PhysicalFormulas q (b v))
    (glue : ∀ (i : A.Child v) (x : A.socket i.val) (rim : x.val ∈ frontier (A.socket i.val)),
      b v (seamSource i x rim) = b (some i.val) (seamTarget i.val x rim))
    (children : ∀ i : A.Child v, Filled A q b (some i.val)) : Nonempty (Filled A q b v) := by
  classical
  let J := Option (A.Child v)
  let rep (x : A.part v none) : A.region v := ⟨x.val.val,x.property⟩
  let socket (i : A.Child v) (x : A.part v (some i)) : A.socket i.val := ⟨x.val.val,x.property⟩
  let patch : (j : J) → A.part v j → Y
    | none,x => b v (rep x)
    | some i,x => (children i).map (A.marking i.val (socket i x))
  have cp (j : J) : Continuous (patch j) := by
    cases j with
    | none => exact cb.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    | some i => exact (children i).continuous.comp ((A.marking i.val).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have boundary (i : A.Child v) (x : A.cap v) (hc : x ∈ A.part v none)
      (hs : x ∈ A.part v (some i)) : patch none ⟨x,hc⟩ = patch (some i) ⟨x,hs⟩ := by
    let u := socket i ⟨x,hs⟩
    have hr : u.val ∈ frontier (A.socket i.val) := ⟨subset_closure hs,hc.2 i.val i.property⟩
    exact (glue i u hr).trans ((children i).agrees (seamTarget i.val u hr)).symm
  have agree (i j : J) (x : A.cap v) (hi : x ∈ A.part v i) (hj : x ∈ A.part v j) :
      patch i ⟨x,hi⟩ = patch j ⟨x,hj⟩ := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact boundary j x hi hj
    | some i =>
      cases j with
      | none => exact (boundary i x hj hi).symm
      | some j =>
        by_cases eq : i = j
        · subst j; rfl
        · exact (disjoint_left.mp (A.siblings i.val j.val (i.property.trans j.property.symm)
            (fun e => eq (Subtype.ext e))) hi hj).elim
  obtain ⟨g,cg,hg⟩ := paste_finite_closed (A.part v) (A.part_closed v) (A.part_covers v) patch cp agree
  have fs (j : J) : ∃ F : Finset (E →ᵃ[ℝ] V), ∀ x : A.part v j, ∃ L ∈ F, q (patch j x) = L x.val.val := by
    cases j with
    | none =>
      obtain ⟨F,hF⟩ := fb
      exact ⟨F,fun x => hF (rep x)⟩
    | some i =>
      obtain ⟨F,hF⟩ := (children i).formulas
      obtain ⟨G,hG⟩ := A.affine i.val
      refine ⟨Finset.image₂ AffineMap.comp F G,fun x => ?_⟩
      obtain ⟨L,hL,eq⟩ := hF (A.marking i.val (socket i x))
      obtain ⟨M,hM,em⟩ := hG (socket i x)
      exact ⟨L.comp M,Finset.mem_image₂.mpr ⟨L,hL,M,hM,rfl⟩,eq.trans (congrArg L em)⟩
  let := Fintype.ofFinite J
  choose F hF using fs
  refine ⟨⟨g,cg,⟨Finset.univ.biUnion F,fun x => ?_⟩,fun x => hg none ⟨A.intoCap x,x.property⟩,fun x => ?_⟩⟩
  · obtain ⟨j,hj⟩ := A.part_covers v x
    obtain ⟨L,hL,eq⟩ := hF j ⟨x,hj⟩
    exact ⟨L,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hL⟩,(congrArg q (hg j ⟨x,hj⟩)).trans eq⟩
  · obtain ⟨j,hj⟩ := A.part_covers v x
    cases j with
    | none => exact ⟨v,rep ⟨x,hj⟩,reached,hg none ⟨x,hj⟩,rfl⟩
    | some i =>
      let u := socket i ⟨x,hj⟩
      obtain ⟨w,z,rw',val',place⟩ := (children i).from_region (A.marking i.val u)
      have atParent : A.position (some i.val) (A.marking i.val u) = A.position v x := by
        obtain ⟨i,hi⟩ := i
        subst v
        exact A.position_attached i reached u
      exact ⟨w,z,rw',(hg (some i) ⟨x,hj⟩).trans val',atParent.symm.trans place⟩

/-- All reattached regions reachable from the unaltered outer rim assemble
into a physically finite-affine embedded disk once the resolved patches
have their prescribed fibers. -/
theorem fill_root [Finite I] (cb : ∀ v, Continuous (b v)) (fb : ∀ v, PhysicalFormulas q (b v))
    (glue : ∀ v (i : A.Child v) (x : A.socket i.val) (rim : x.val ∈ frontier (A.socket i.val)),
      b v (seamSource i x rim) = b (some i.val) (seamTarget i.val x rim))
    (fibers : ∀ v w, Reached A.parent v → Reached A.parent w → ∀ (x : A.region v) (y : A.region w),
      b v x = b w y → A.position v (A.intoCap x) = A.position w (A.intoCap y)) :
    ∃ g : A.cap none → Y, Continuous g ∧ Injective g ∧ PhysicalFormulas q g ∧
      (∀ x : A.region none, g (A.intoCap x) = b none x) ∧
      ∀ x, ∃ (v : Option I) (z : A.region v), Reached A.parent v ∧ g x = b v z := by
  classical
  have all := AttachmentTree.from_children A.parent (P := fun v => Nonempty (Filled A q b v))
    (fun v reached ih => fill_one v reached (cb v) (fb v) (glue v) (fun i => (ih i.val i.property).some))
  obtain ⟨D⟩ := all none (AttachmentTree.root_reached _)
  refine ⟨D.map,D.continuous,?_,D.formulas,D.agrees,fun x => ?_⟩
  · intro x y eq
    obtain ⟨v,z,rv,vx,px⟩ := D.from_region x
    obtain ⟨w,u,rw',vy,py⟩ := D.from_region y
    have same := fibers v w rv rw' z u (vx.symm.trans (eq.trans vy))
    exact Subtype.ext ((A.position_root x).symm.trans (px.trans (same.trans (py.symm.trans (A.position_root y)))))
  · obtain ⟨v,z,rv,h,_⟩ := D.from_region x
    exact ⟨v,z,rv,h⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.CapAttachments
