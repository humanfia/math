import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Diagram

namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact
open Submission.Lib.BraidLee

/-- A single local cancellation and the closed walk around its isolated circle. -/
inductive Move where
  | curl (j : Fin 62) (v sj : Bool) (loop : List (Fin 558))
  | bigon (j k : Fin 62) (sj sk : Bool) (loop : List (Fin 558))

namespace Move
def next : Move → Face braid → Face braid
  | .curl j v sj _, F => (F.fix j v).pin (corner j sj) (!v)
  | .bigon j k _ _ _, F => (F.fix j true).fix k false

def freeTest (F : Face braid) (j : Fin 62) := decide (j ∉ F.bits.map Prod.fst)

def traces (F : Face braid) (r : Fin 558) (loop : List (Fin 558)) :=
  pathTest (chart.link (F.mask false) (F.mask true)) r loop

def inside (j : Fin 62) (sj : Bool) (loop : List (Fin 558)) :=
  decide (address j sj ∈ loop) && decide (address j (!sj) ∉ loop)

def check : Move → Face braid → Bool
  | .curl j v sj l,F => freeTest F j && traces (F.fix j v) (address j sj) l && inside j sj l
  | .bigon j k sj sk l,F => decide (j ≠ k) && freeTest F j && freeTest F k &&
      traces ((F.fix j false).fix k true) (address j sj) l && inside j sj l && inside k sk l

theorem sound (m : Move) (F : Face braid) (ok : m.check F = true) : (m.next F).Good → F.Good := by
  cases m with
  | curl j v sj l =>
    simp only [check,inside,freeTest,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    exact chart.curlCert F j v sj l _ _ ok.1.1 rfl rfl ok.1.2 ok.2.1 ok.2.2
  | bigon j k sj sk l =>
    simp only [check,inside,freeTest,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    exact chart.bigonCert F j k sj sk l _ _ ok.1.1.1.1.1 ok.1.1.1.1.2 ok.1.1.1.2 rfl rfl
      ok.1.1.2 ok.1.2.1 ok.1.2.2 ok.2.1 ok.2.2
end Move

/-- Resolution branches, local cancellations and terminal grading bounds. -/
inductive Certificate where
  | move (m : Move) (rest : Certificate)
  | resolve (j : Fin 62) (zero one : Certificate)
  | fewOnes
  | lowQuantum (cycles : List (List (Fin 558)))

namespace Certificate
def check : Certificate → Face braid → Bool
  | .move m c,F => m.check F && c.check (m.next F)
  | .resolve j l r,F => l.check (F.fix j false) && r.check (F.fix j true)
  | .fewOnes,F => decide (bitCount F.upper < 35)
  | .lowQuantum cycles,F =>
    (cycles.all (fun l => pathTest (chart.topLink (F.mask false)) (l.headD 0) l)) &&
    decide (numberBits Fin.val cycles.flatten = 2 ^ 558 - 1) &&
    decide (cycles.length + bitCount F.upper + 27 < 1 + 2 * F.pins.countP Prod.snd + 2 * 35)

theorem sound (c : Certificate) (F : Face braid) (ok : c.check F = true) : F.Good := by
  induction c generalizing F with
  | move m c ih =>
    obtain ⟨hm,hr⟩ := Bool.and_eq_true_iff.mp ok
    exact m.sound F hm (ih _ hr)
  | resolve j l r hl hr =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp ok
    exact F.branch j (hl _ h₀) (hr _ h₁)
  | fewOnes => exact F.fewOnes (of_decide_eq_true ok)
  | lowQuantum cycles =>
    simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    exact F.lowQuantum _ (chart.upperCount F cycles _ rfl ok.1.1 ok.1.2) ok.2
end Certificate

end Submission.Obl.Piccirillo__shearedDoubleZeroExact
