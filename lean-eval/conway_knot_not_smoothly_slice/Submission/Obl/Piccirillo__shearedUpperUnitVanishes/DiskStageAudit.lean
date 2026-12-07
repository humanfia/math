-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageAudit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCoverage

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskStageAudit.lean. -/

/-! The expanded table can be checked directly with the stored dot arrows.
Their Fourier identity identifies the underlying map. Only the child-label
bound is needed to interpret an arrow between the numbered generators. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem Lookups.ports_eq (b : Lookups) (c : Crossing) (t : Table) (l : Layout)
    (he : l = (c.context t).layout)
    (ok : ∀ i < b.portBook.size, b.portBook.validAt portCodec (c.matchPorts l) i = true) :
    (b.ops c l).ports = (c.geometry t).ports := by
  subst l
  funext k
  change ((b.portBook.read portCodec (c.matchPorts _) k).matching,
    (b.portBook.read portCodec (c.matchPorts _) k).closed.length) = _
  rw [Book.read_eq _ _ _ ok]
  rfl

def labelCheck (c : Crossing) (l : Layout) (b : Lookups) (i : ℕ) : Bool :=
  let q := liftCodec.key (b.liftBook.keys.get i)
  let count := ((b.ops c l).ports ⟨q.src,q.low⟩).2
  (liftCodec.unpack (b.liftBook.values.get i)).all (fun p => p.1 < 2^count)

theorem bounds_on_hit (c : Crossing) (l : Layout) (b : Lookups)
    (ok : ∀ i < b.liftBook.size, labelCheck c l b i = true) (q : LiftKey)
    (hit : b.liftBook.hit liftCodec q = true) :
    ∀ p ∈ (b.ops c l).incoming q, p.1 < 2^((b.ops c l).ports ⟨q.src,q.low⟩).2 := by
  obtain ⟨i,hi,hq,hr⟩ := b.liftBook.get_hit liftCodec (b.localOps c l).incoming q hit
  intro p hp
  change p ∈ b.liftBook.read liftCodec (b.localOps c l).incoming q at hp
  rw [hr] at hp
  have hh := ok i hi
  simp only [labelCheck,hq] at hh
  exact of_decide_eq_true (List.all_eq_true.mp hh p hp)

theorem extension_of_port_checks (ops : Ops) (c : Crossing) (t u : Table) (chart : IndexChart)
    (heq : ops.ports = (c.geometry t).ports)
    (old : ∀ i < t.size, checkOld ops t u chart i = true)
    (newRow : ∀ i < u.size, checkNew ops c t u chart i = true)
    (ends : checkEnds ops c t u chart = true) :
    Extension c t u chart.fromId chart.idOf ops := by
  cases ops with
  | mk ports incoming =>
    change ports = (c.geometry t).ports at heq
    subst ports
    simp only [checkNew,checkEnds,Bool.and_eq_true,beq_iff_eq] at ends newRow
    refine ⟨?_,fun i hi => (newRow i hi).1.1.1.1,fun i hi => (newRow i hi).1.1.1.2,
      ends.1.1,ends.1.2,fun i hi => (newRow i hi).1.1.2,fun i hi => (newRow i hi).1.2,
      fun i hi => (newRow i hi).2,ends.2⟩
    intro i hi z hz
    have h := List.all_eq_true.mp (old i hi) z hz
    simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
