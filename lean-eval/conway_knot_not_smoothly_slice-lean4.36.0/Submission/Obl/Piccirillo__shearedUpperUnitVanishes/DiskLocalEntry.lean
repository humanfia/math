-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLocalEntry.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointLookup
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointMatrix
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCoverage

/- Ported from this LOT tree, o134/x0351 at 5eaba27, DiskLocalEntry.lean. -/

/-! Use the colored gluing law on the actual sparse rows and the marked
projection. All table lookups are discharged at their complete keys. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
namespace Joint
open DiskValue

abbrev HasFormula (c : Crossing) (l : Layout) (b : Lookups) (q : LiftKey) : Prop :=
  let A := fromKey c l b ⟨q.src,q.low⟩
  let B := fromKey c l b ⟨q.dst,q.high⟩
  ∀ (φ : Color l.outerPorts.length), fits A.matching φ = true → fits B.matching φ = true →
  ∀ x < 2^A.count,
    output A B φ x ((b.ops c l).incoming q) =
      (basis B.count * coloredBlock l q.src q.dst (c.resolve q.low) (c.resolve q.high) q.dots A B φ *
        dual A.count) (labels B.count q.label) (labels A.count x)

theorem formula_of_hit (c : Crossing) (l : Layout) (b : Lookups)
    (h : ∀ i < b.liftBook.size, entryCheck c l b i = true) (q : LiftKey)
    (hit : b.liftBook.hit liftCodec q = true) : HasFormula c l b q := by
  obtain ⟨i,hi,eq,read⟩ := b.liftBook.get_hit liftCodec (b.localOps c l).incoming q hit
  have checked := h i hi
  simp only [entryCheck,eq] at checked
  intro φ hA hB x hx
  change output _ _ _ _ (b.liftBook.read liftCodec (b.localOps c l).incoming q) = _
  rw [read]
  exact converted _ _ _ _ _ _ _ _ _ _ checked φ hA hB x hx

/-- The two summands of an enlarged differential and the orientation
projection only use entries for which the gluing formula has been verified. -/
theorem formulas_on_rows (c : Crossing) (l : Layout) (b : Lookups) (t u : Table) (chart : IndexChart)
    (checked : ∀ i < b.liftBook.size, entryCheck c l b i = true)
    (covered : Coverage.Covered b.liftBook c t u chart) :
    (∀ i < u.size, let z := chart.fromId i; ∀ a ∈ t.incoming z.parent,
      HasFormula c l b (Coverage.query t a (t.vertex z.parent).matching z.bit z.bit z.label)) ∧
    (∀ i < u.size, let z := chart.fromId i; z.bit = true →
      HasFormula c l b ⟨(t.vertex z.parent).matching,(t.vertex z.parent).matching,false,true,0,z.label⟩) ∧
    (∀ a ∈ t.mark, HasFormula c l b (Coverage.query t a t.oriented c.negative c.negative 0)) :=
  ⟨fun i hi a ha => formula_of_hit _ _ _ checked _ (covered.old i hi a ha).2,
   fun _ hi h => formula_of_hit _ _ _ checked _ (covered.edge hi h),
   fun a ha => formula_of_hit _ _ _ checked _ (covered.marked a ha).2⟩

end Joint
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
