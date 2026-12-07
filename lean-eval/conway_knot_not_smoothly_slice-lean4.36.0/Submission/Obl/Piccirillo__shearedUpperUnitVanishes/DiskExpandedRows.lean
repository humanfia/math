-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskExpandedRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskExpansion
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskExpandedRows.lean. -/

/-! The expanded row splits into the old differential tensored with the
identity and the new crossing saddle with its Koszul sign. The marked row
uses the oriented smoothing and the unit coefficient of its new circles. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Expansion

variable {F : Type*} [CommRing F]

theorem selected_collect (j : ℕ) (w : ℕ → F) (ts : List Term) :
    selected j w (collect ts) = selected j w ts := Rows.eval_collect _ _

theorem selected_append (j : ℕ) (w : ℕ → F) (xs ys : List Term) :
    selected j w (xs++ys) = selected j w xs + selected j w ys := by simp [selected,Rows.eval]

theorem selected_flatMap {α : Type*} (j : ℕ) (w : ℕ → F) (xs : List α) (f : α → List Term) :
    selected j w (xs.flatMap f) = (xs.map (fun a => selected j w (f a))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,selected_append,ih,List.map_cons,List.sum_cons]

def contribution (ops : Ops) (t : Table) (a : Term) (target : Matching) (low high : Bool)
    (y : ℕ) (scale : ℤ) (z : Child) (w : ℕ → F) : F :=
  if a.src = z.parent ∧ low = z.bit then
    (scale:F)*a.coeff*measure z.label w (ops.incoming (Coverage.query t a target low high y)) else 0

namespace Attachment

private theorem edgeValid (S : Stage) (H : S.Attachment) {i : ℕ} (hi : i < S.expanded.size) :
    Coverage.validTerm S.before ⟨(S.chart.fromId i).parent,0,1⟩ = true := by
  have h := H.extension.noExtra i hi
  simp only [Ops.admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  simp [Coverage.validTerm,h.1.1,h.1.2]

theorem selected_row (S : Stage) (H : S.Attachment) {i j : ℕ} (hi : i < S.expanded.size)
    (hj : j < S.expanded.size) (w : ℕ → F) :
    let t := S.before
    let op := S.books.ops S.crossing S.layout
    let y := S.chart.fromId i
    let z := S.chart.fromId j
    let b := (t.vertex y.parent).matching
    selected j w (S.expanded.incoming i) =
      ((t.incoming y.parent).map (fun a => contribution op t a b y.bit y.bit y.label 1 z w)).sum +
      (if y.bit then contribution op t ⟨y.parent,0,1⟩ b false true y.label
        (if (t.vertex y.parent).hom % 2 = 0 then 1 else -1) z w else 0) := by
  dsimp only
  rw [H.extension.differential i hi,Ops.atRow,selected_collect,selected_append,selected_flatMap]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    exact lift_selected_at H.extension a (H.coverage.old i hi a ha).1 _ _ _ _ _ hj w
      (H.bounded _ (H.coverage.old i hi a ha).2)
  · split
    · rename_i bit
      exact lift_selected_at H.extension _ (edgeValid S H hi) _ _ _ _ _ hj w
        (H.bounded _ (H.coverage.edge hi bit))
    · rfl

theorem selected_mark (S : Stage) (H : S.Attachment) {j : ℕ} (hj : j < S.expanded.size) (w : ℕ → F) :
    let t := S.before
    let op := S.books.ops S.crossing S.layout
    let v := S.crossing.negative
    selected j w S.expanded.mark =
      (t.mark.map (fun a => contribution op t a t.oriented v v 0 1 (S.chart.fromId j) w)).sum := by
  dsimp only
  rw [H.extension.marked,Ops.atMark,selected_collect,selected_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact lift_selected_at H.extension a (H.coverage.marked a ha).1 _ _ _ _ _ hj w
    (H.bounded _ (H.coverage.marked a ha).2)

theorem matching (S : Stage) (H : S.Attachment) {i : ℕ} (hi : i < S.expanded.size) :
    let z := S.chart.fromId i
    (S.expanded.vertex i).matching =
      (Joint.fromKey S.crossing S.layout S.books ⟨(S.before.vertex z.parent).matching,z.bit⟩).matching := by
  dsimp only
  rw [H.extension.graded i hi]
  change ((S.crossing.geometry S.before).ports _).1 = _
  rw [← H.ports]
  rfl

theorem oriented (S : Stage) (H : S.Attachment) :
    S.expanded.oriented = (Joint.fromKey S.crossing S.layout S.books ⟨S.before.oriented,S.crossing.negative⟩).matching := by
  exact H.extension.orientation.trans
    (congrArg (fun ports : PortKey → Matching × ℕ => (ports ⟨S.before.oriented,S.crossing.negative⟩).1) H.ports).symm

theorem width (S : Stage) (H : S.Attachment) : S.expanded.boundary.length = S.layout.outerPorts.length := by
  rw [H.extension.boundary,H.geometry]
  simp [Context.layout]

end Attachment

theorem selected_row (S : Stage) (H : S.Verified) {i j : ℕ} (hi : i < S.expanded.size)
    (hj : j < S.expanded.size) (w : ℕ → F) :
    let t := S.before
    let op := S.books.ops S.crossing S.layout
    let y := S.chart.fromId i
    let z := S.chart.fromId j
    let b := (t.vertex y.parent).matching
    selected j w (S.expanded.incoming i) =
      ((t.incoming y.parent).map (fun a => contribution op t a b y.bit y.bit y.label 1 z w)).sum +
      (if y.bit then contribution op t ⟨y.parent,0,1⟩ b false true y.label
        (if (t.vertex y.parent).hom % 2 = 0 then 1 else -1) z w else 0) :=
  @Attachment.selected_row F _ S H.attachment i j hi hj w

theorem selected_mark (S : Stage) (H : S.Verified) {j : ℕ} (hj : j < S.expanded.size) (w : ℕ → F) :
    let t := S.before
    let op := S.books.ops S.crossing S.layout
    let v := S.crossing.negative
    selected j w S.expanded.mark =
      (t.mark.map (fun a => contribution op t a t.oriented v v 0 1 (S.chart.fromId j) w)).sum :=
  @Attachment.selected_mark F _ S H.attachment j hj w

theorem matching (S : Stage) (H : S.Verified) {i : ℕ} (hi : i < S.expanded.size) :
    let z := S.chart.fromId i
    (S.expanded.vertex i).matching =
      (Joint.fromKey S.crossing S.layout S.books ⟨(S.before.vertex z.parent).matching,z.bit⟩).matching :=
  @Attachment.matching S H.attachment i hi

theorem oriented (S : Stage) (H : S.Verified) :
    S.expanded.oriented = (Joint.fromKey S.crossing S.layout S.books ⟨S.before.oriented,S.crossing.negative⟩).matching :=
  @Attachment.oriented S H.attachment

theorem width (S : Stage) (H : S.Verified) : S.expanded.boundary.length = S.layout.outerPorts.length :=
  @Attachment.width S H.attachment

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Expansion
