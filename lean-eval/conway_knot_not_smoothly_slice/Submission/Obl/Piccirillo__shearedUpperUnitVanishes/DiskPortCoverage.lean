-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskPortCoverage.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCoverage

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskPortCoverage.lean. -/

/-! Both smoothings of each live parent and of the marked matching have a
closed-circle and boundary-port record in the packed forest. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Coverage

def bothPorts (b : Book) (m : Matching) : Bool :=
  b.hit portCodec ⟨m,false⟩ && b.hit portCodec ⟨m,true⟩

def parentPorts (b : Book) (t : Table) (i : ℕ) : Bool :=
  !t.live i || bothPorts b (t.vertex i).matching

structure PortsCovered (b : Book) (t : Table) : Prop where
  parents : ∀ i < t.size, parentPorts b t i = true
  mark : bothPorts b t.oriented = true

private theorem both_iff (b : Book) (m : Matching) (ok : bothPorts b m = true) (v : Bool) :
    b.hit portCodec ⟨m,v⟩ = true := by
  exact match v with
    | false => (Bool.and_eq_true_iff.mp ok).1
    | true => (Bool.and_eq_true_iff.mp ok).2

theorem PortsCovered.parent {b : Book} {t : Table} (h : PortsCovered b t) (i : ℕ)
    (hi : i < t.size) (alive : t.live i = true) (v : Bool) :
    b.hit portCodec ⟨(t.vertex i).matching,v⟩ = true :=
  both_iff b _ (by simpa [parentPorts,alive] using h.parents i hi) v

theorem PortsCovered.oriented {b : Book} {t : Table} (h : PortsCovered b t) (v : Bool) :
    b.hit portCodec ⟨t.oriented,v⟩ = true := both_iff b _ h.mark v

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Coverage
