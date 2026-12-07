-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PairedRegions.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PairedRegions.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PairedRegions.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.FillAttachments
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PolygonRegions

/-! How the two quadrant labels determine every identification of resolved regions. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas)
open AttachmentTree (Reached)

noncomputable section

variable {I Y : Type*}

/-- Each physical double curve has two distinct parameter circles. -/
def partner (I : Type*) : Equiv.Perm (I × Bool) where
  toFun i := (i.1,!i.2)
  invFun i := (i.1,!i.2)
  left_inv i := Prod.ext rfl (Bool.not_not i.2)
  right_inv i := Prod.ext rfl (Bool.not_not i.2)

theorem partner_involution (i : I × Bool) : partner I (partner I i) = i :=
  Prod.ext rfl (Bool.not_not i.2)

/-- First- and second-sheet exteriors use opposite bevels. On the inside of
either rim its choice is reversed. -/
def seamSide (v : Option (I × Bool)) (i : I × Bool) : Bool := by
  classical
  exact if v = some i then !i.2 else i.2

theorem inner_side (i : I × Bool) : seamSide (some i) i = !i.2 := ite_eq_left rfl

theorem parent_side {J : NestedPolygons (I × Bool)} (N : J.Parents) (i : I × Bool) :
    seamSide (N.parent i) i = i.2 := by
  apply ite_eq_right
  intro eq
  exact J.not_deep (some i) (by simpa only [eq] using N.inside i)

/-- Mark an entire pair of parameter disks by extending the correspondence
of their double rims. Away from the rims the two fillings may be unrelated. -/
structure PairedCaps (J : NestedPolygons (I × Bool)) (f : Plane → Y) where
  mark : ∀ i, J.cap (some (partner I i)) ≃ₜ J.cap (some i)
  affine : ∀ i, ChartFormulas (mark i)
  rim : ∀ i (x : J.cap (some (partner I i))), x.val ∈ J.rim (some (partner I i)) → (mark i x).val ∈ J.rim (some i)
  trace : ∀ i (x : J.cap (some (partner I i))), x.val ∈ J.rim (some (partner I i)) → f (mark i x).val = f x.val
  injective_rim : ∀ i, InjOn f (J.rim (some i))
  collisions : ∀ x ∈ J.cap none, ∀ y ∈ J.cap none, f x = f y → x ≠ y →
    ∃ i : I × Bool, x ∈ J.rim (some i) ∧ y ∈ J.rim (some (partner I i))

namespace PairedCaps

variable {J : NestedPolygons (I × Bool)} {f : Plane → Y} (P : PairedCaps J f) (N : J.Parents)

def attachments : CapAttachments (I × Bool) Plane := N.reattach (partner I) P.mark P.affine P.rim

theorem region_eq (v : Option (I × Bool)) : (P.attachments N).region v = N.cutRegion v :=
  N.reattach_region (partner I) P.mark P.affine P.rim v

theorem position_across (i : I × Bool) (x : J.cap (some (partner I i))) (y : J.cap (some i))
    (rx : x.val ∈ J.rim (some (partner I i))) (ry : y.val ∈ J.rim (some i)) (shared : f x.val = f y.val)
    (reached : Reached (P.attachments N).parent (N.parent (partner I i))) :
    (P.attachments N).position (N.parent (partner I i)) ⟨x.val,interior_subset (N.inside _ x.property)⟩ =
      (P.attachments N).position (some i) y := by
  have point : P.mark i x = y := Subtype.ext (P.injective_rim i (P.rim i x rx) ry ((P.trace i x rx).trans shared))
  exact ((P.attachments N).position_attached i reached x).symm.trans
    (congrArg ((P.attachments N).position (some i)) point)

/-- Equal physical values with equal quadrant labels give one root parameter.
For a true double the equality crosses a sewn cuff. For the same source
parameter any two occurrences at an old cuff have opposite quadrant labels. -/
theorem positions_of_quadrants [Finite I] (v w : Option (I × Bool))
    (rv : Reached (P.attachments N).parent v) (rw' : Reached (P.attachments N).parent w)
    (x : (P.attachments N).region v) (y : (P.attachments N).region w) (eq : f x.val = f y.val)
    (labels : ∀ i j : I × Bool, i.1 = j.1 → x.val ∈ J.rim (some i) → y.val ∈ J.rim (some j) →
      seamSide v i = seamSide w j) :
    (P.attachments N).position v ((P.attachments N).intoCap x) =
      (P.attachments N).position w ((P.attachments N).intoCap y) := by
  have hx : x.val ∈ N.cutRegion v := P.region_eq N v ▸ x.property
  have hy : y.val ∈ N.cutRegion w := P.region_eq N w ▸ y.property
  have root (a : Option (I × Bool)) : J.cap a ⊆ J.cap none := by
    cases a with
    | none => exact Subset.rfl
    | some i => exact (J.within i).trans interior_subset
  have flip (s : Bool) : s ≠ !s := by cases s <;> decide
  by_cases same : x.val = y.val
  · rcases N.regions_meet v w hx (same ▸ hy) with vw|⟨i,r,⟨a,b⟩|⟨a,b⟩⟩
    · subst w
      exact congrArg ((P.attachments N).position v) (Subtype.ext same)
    · have h := labels i i rfl r (same ▸ r)
      rw [a,b,inner_side,parent_side] at h
      exact (flip i.2 h.symm).elim
    · have h := labels i i rfl r (same ▸ r)
      rw [a,b,inner_side,parent_side] at h
      exact (flip i.2 h).elim
  obtain ⟨i,xi,yi⟩ := P.collisions x.val (root v hx.1) y.val (root w hy.1) eq same
  have label := labels i (partner I i) rfl xi yi
  rcases N.regions_at_rim i v hx xi with vi|vi <;> rcases N.regions_at_rim (partner I i) w hy yi with wi|wi
  · rw [vi,wi,inner_side,inner_side] at label
    exact (flip (!i.2) label).elim
  · subst v
    subst w
    exact (P.position_across N i ⟨y.val,J.rim_in_cap _ yi⟩ ⟨x.val,J.rim_in_cap _ xi⟩ yi xi eq.symm rw').symm
  · subst v
    subst w
    have xi' : x.val ∈ J.rim (some (partner I (partner I i))) := by rwa [partner_involution]
    have reached : Reached (P.attachments N).parent (N.parent (partner I (partner I i))) := by rwa [partner_involution]
    have places := P.position_across N (partner I i)
      ⟨x.val,J.rim_in_cap _ xi'⟩ ⟨y.val,J.rim_in_cap _ yi⟩ xi' yi eq reached
    obtain ⟨k,t⟩ := i
    cases t <;> exact places
  · rw [vi,wi,parent_side,parent_side] at label
    exact (flip i.2 label).elim

end PairedCaps

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
