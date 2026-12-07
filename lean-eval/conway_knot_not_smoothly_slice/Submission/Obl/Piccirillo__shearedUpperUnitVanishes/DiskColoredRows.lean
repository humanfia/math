-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColoredRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskExpandedRows

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColoredRows.lean. -/

/-! The actual expanded differential and all-unit row in external color
coordinates. Every summand is the Fourier conversion of an old disk arrow
and a crossing arrow on one common joint color assignment. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Expansion
open DiskValue Joint

abbrev StageColor (S : Stage) := Color S.layout.outerPorts.length

noncomputable def fourierLift (S : Stage) (φ : StageColor S) (q : LiftKey) (x : ℕ) : ℂ :=
  let A := fromKey S.crossing S.layout S.books ⟨q.src,q.low⟩
  let B := fromKey S.crossing S.layout S.books ⟨q.dst,q.high⟩
  (basis B.count * coloredBlock S.layout q.src q.dst (S.crossing.resolve q.low) (S.crossing.resolve q.high)
    q.dots A B φ * dual A.count) (labels B.count q.label) (labels A.count x)

noncomputable def fourierContribution (S : Stage) (φ : StageColor S) (a : Term) (target : Matching)
    (low high : Bool) (y : ℕ) (scale : ℤ) (z : Child) : ℂ :=
  if a.src = z.parent ∧ low = z.bit then
    (scale:ℂ)*a.coeff * fourierLift S φ (Coverage.query S.before a target low high y) z.label else 0

namespace Attachment

theorem label_range (S : Stage) (H : S.Attachment) {j : ℕ} (hj : j < S.expanded.size) :
    let z := S.chart.fromId j
    z.label < 2^(fromKey S.crossing S.layout S.books ⟨(S.before.vertex z.parent).matching,z.bit⟩).count := by
  have h := H.extension.noExtra j hj
  simp only [Ops.admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := h.2
  rw [← H.ports] at he
  exact he

theorem contribution_eq (S : Stage) (H : S.Attachment) (φ : StageColor S)
    (a : Term) (b : Matching) (low high : Bool) (y : ℕ) (scale : ℤ) {j : ℕ} (hj : j < S.expanded.size)
    (out : Matching) (hout : out = (fromKey S.crossing S.layout S.books ⟨b,high⟩).matching)
    (srcFits : fits (S.expanded.vertex j).matching φ = true) (dstFits : fits out φ = true)
    (hit : S.books.liftBook.hit liftCodec (Coverage.query S.before a b low high y) = true) :
    contribution (S.books.ops S.crossing S.layout) S.before a b low high y scale (S.chart.fromId j)
        (value φ (S.expanded.vertex j).matching out) =
      fourierContribution S φ a b low high y scale (S.chart.fromId j) := by
  let z := S.chart.fromId j
  by_cases h : a.src = z.parent ∧ low = z.bit
  · let q := Coverage.query S.before a b low high y
    let A := fromKey S.crossing S.layout S.books ⟨q.src,low⟩
    let B := fromKey S.crossing S.layout S.books ⟨b,high⟩
    have src : (S.expanded.vertex j).matching = A.matching := by
      simpa only [A,q,Coverage.query,h.1,h.2,z] using matching S H hj
    have range : z.label < 2^A.count := by
      simpa only [A,q,Coverage.query,h.1,h.2,z] using label_range S H hj
    have law := formula_of_hit S.crossing S.layout S.books H.joint q hit φ (src ▸ srcFits) (hout ▸ dstFits) z.label range
    unfold contribution fourierContribution
    rw [ite_eq_left h,ite_eq_left h,src,hout]
    rw [measure_output φ A B]
    exact congrArg (fun v : ℂ => (scale:ℂ)*a.coeff*v) law
  · simp only [contribution,fourierContribution,show ¬(a.src = (S.chart.fromId j).parent ∧ low = (S.chart.fromId j).bit) from h,ite_false]

/-- The two terms on the right are respectively the old differential with
fixed smoothing, and the new crossing edge with fixed parent. -/
theorem colored_row (S : Stage) (H : S.Attachment) (φ : StageColor S) {i j : ℕ}
    (hi : i < S.expanded.size) (hj : j < S.expanded.size)
    (src : fits (S.expanded.vertex j).matching φ = true) (dst : fits (S.expanded.vertex i).matching φ = true) :
    let t := S.before
    let z := S.chart.fromId j
    let y := S.chart.fromId i
    let b := (t.vertex y.parent).matching
    selected j (value φ (S.expanded.vertex j).matching (S.expanded.vertex i).matching) (S.expanded.incoming i) =
      ((t.incoming y.parent).map (fun a => fourierContribution S φ a b y.bit y.bit y.label 1 z)).sum +
      (if y.bit then fourierContribution S φ ⟨y.parent,0,1⟩ b false true y.label
        (if (t.vertex y.parent).hom % 2 = 0 then 1 else -1) z else 0) := by
  dsimp only
  rw [selected_row S H hi hj]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    exact contribution_eq S H φ a _ _ _ _ _ hj _ (matching S H hi) src dst (H.coverage.old i hi a ha).2
  · split <;> rename_i h
    · exact contribution_eq S H φ _ _ false true _ _ hj _
        (by simpa only [h] using matching S H hi) src dst (H.coverage.edge hi h)
    · rfl

theorem colored_mark (S : Stage) (H : S.Attachment) (φ : StageColor S) {j : ℕ} (hj : j < S.expanded.size)
    (src : fits (S.expanded.vertex j).matching φ = true) (dst : fits S.expanded.oriented φ = true) :
    let t := S.before
    let v := S.crossing.negative
    selected j (value φ (S.expanded.vertex j).matching S.expanded.oriented) S.expanded.mark =
      (t.mark.map (fun a => fourierContribution S φ a t.oriented v v 0 1 (S.chart.fromId j))).sum := by
  dsimp only
  rw [selected_mark S H hj]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact contribution_eq S H φ a _ _ _ _ _ hj _ (oriented S H) src dst (H.coverage.marked a ha).2

end Attachment

theorem label_range (S : Stage) (H : S.Verified) {j : ℕ} (hj : j < S.expanded.size) :
    let z := S.chart.fromId j
    z.label < 2^(fromKey S.crossing S.layout S.books ⟨(S.before.vertex z.parent).matching,z.bit⟩).count :=
  @Attachment.label_range S H.attachment j hj

theorem contribution_eq (S : Stage) (H : S.Verified) (φ : StageColor S)
    (a : Term) (b : Matching) (low high : Bool) (y : ℕ) (scale : ℤ) {j : ℕ} (hj : j < S.expanded.size)
    (out : Matching) (hout : out = (fromKey S.crossing S.layout S.books ⟨b,high⟩).matching)
    (srcFits : fits (S.expanded.vertex j).matching φ = true) (dstFits : fits out φ = true)
    (hit : S.books.liftBook.hit liftCodec (Coverage.query S.before a b low high y) = true) :
    contribution (S.books.ops S.crossing S.layout) S.before a b low high y scale (S.chart.fromId j)
        (value φ (S.expanded.vertex j).matching out) =
      fourierContribution S φ a b low high y scale (S.chart.fromId j) :=
  @Attachment.contribution_eq S H.attachment φ a b low high y scale j hj out hout srcFits dstFits hit

theorem colored_row (S : Stage) (H : S.Verified) (φ : StageColor S) {i j : ℕ}
    (hi : i < S.expanded.size) (hj : j < S.expanded.size)
    (src : fits (S.expanded.vertex j).matching φ = true) (dst : fits (S.expanded.vertex i).matching φ = true) :
    let t := S.before
    let z := S.chart.fromId j
    let y := S.chart.fromId i
    let b := (t.vertex y.parent).matching
    selected j (value φ (S.expanded.vertex j).matching (S.expanded.vertex i).matching) (S.expanded.incoming i) =
      ((t.incoming y.parent).map (fun a => fourierContribution S φ a b y.bit y.bit y.label 1 z)).sum +
      (if y.bit then fourierContribution S φ ⟨y.parent,0,1⟩ b false true y.label
        (if (t.vertex y.parent).hom % 2 = 0 then 1 else -1) z else 0) :=
  @Attachment.colored_row S H.attachment φ i j hi hj src dst

theorem colored_mark (S : Stage) (H : S.Verified) (φ : StageColor S) {j : ℕ} (hj : j < S.expanded.size)
    (src : fits (S.expanded.vertex j).matching φ = true) (dst : fits S.expanded.oriented φ = true) :
    let t := S.before
    let v := S.crossing.negative
    selected j (value φ (S.expanded.vertex j).matching S.expanded.oriented) S.expanded.mark =
      (t.mark.map (fun a => fourierContribution S φ a t.oriented v v 0 1 (S.chart.fromId j))).sum :=
  @Attachment.colored_mark S H.attachment φ j hj src dst

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Expansion
