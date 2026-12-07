-- Adapted from LOT o145, 3022beb4 at 3022beb42a1d, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TerminalCodes.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.FinalChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.FaceComparison
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.WalkChart

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

/-! The common list of terminal boundary matchings, ordered by their packed words. -/

def codeGroup00 : List ℕ := [0x13478569a0b2, 0x13654987a0b2, 0x13678945a0b2, 0x13894567a0b2, 0x13896745a0b2, 0x156789a340b2]
def codeGroup01 : List ℕ := [0x158967a340b2, 0x1743a56980b2, 0x1763a94580b2, 0x1765a98340b2, 0x1789a34560b2, 0x1789a56340b2]
def codeGroup02 : List ℕ := [0x19a7834560b2, 0x19a7856340b2, 0x201783456b9a, 0x201785634b9a, 0x204315698b7a, 0x204785691b3a]
def codeGroup03 : List ℕ := [0x206319458b7a, 0x206519834b7a, 0x206549871b3a, 0x206789134b5a, 0x206789451b3a, 0x208913456b7a]
def codeGroup04 : List ℕ := [0x208915634b7a, 0x208945671b3a, 0x208967134b5a, 0x208967451b3a, 0x23478569ab01, 0x23654987ab01]
def codeGroup05 : List ℕ := [0x23678945ab01, 0x23894567ab01, 0x23896745ab01, 0x256789a01b34, 0x256789a34b01, 0x258967a01b34]
def codeGroup06 : List ℕ := [0x258967a34b01, 0x2710a3456b98, 0x2710a5634b98, 0x2740a5691b38, 0x2743a5698b01, 0x2760a9134b58]
def codeGroup07 : List ℕ := [0x2760a9451b38, 0x2763a9458b01, 0x2765a9801b34, 0x2765a9834b01, 0x2789a0134b56, 0x2789a0451b36]
def codeGroup08 : List ℕ := [0x2789a3456b01, 0x2789a5601b34, 0x2789a5634b01, 0x29a780134b56, 0x29a780451b36, 0x29a783456b01]
def codeGroup09 : List ℕ := [0x29a785601b34, 0x29a785634b01, 0x456789ab1032, 0x456789ab2301, 0x458967ab1032, 0x458967ab2301]
def codeGroup10 : List ℕ := [0x4765a98b1032, 0x4765a98b2301, 0x4789a56b1032, 0x4789a56b2301, 0x49a7856b1032, 0x49a7856b2301]
def codeGroup11 : List ℕ := [0x6789ab134052, 0x6789ab201534, 0x6789ab234501, 0x6789ab451032, 0x6789ab452301, 0x69a78b134052]
def codeGroup12 : List ℕ := [0x69a78b201534, 0x69a78b234501, 0x69a78b451032, 0x69a78b452301, 0x871ba3456092, 0x871ba5634092]
def codeGroup13 : List ℕ := [0x872ba0134956, 0x872ba0451936, 0x872ba3456901, 0x872ba5601934, 0x872ba5634901, 0x874ba5691032]
def codeGroup14 : List ℕ := [0x874ba5692301, 0x876ba9134052, 0x876ba9201534, 0x876ba9234501, 0x876ba9451032, 0x876ba9452301]
def codeGroup15 : List ℕ := [0xab1023456798, 0xab1025634798, 0xab1783456092, 0xab1785634092, 0xab2780134956, 0xab2780451936]
def codeGroup16 : List ℕ := [0xab2783456901, 0xab2785601934, 0xab2785634901, 0xab4025691738, 0xab4315698072, 0xab4325698701]
def codeGroup17 : List ℕ := [0xab4785691032, 0xab4785692301, 0xab6029134758, 0xab6029451738, 0xab6319458072, 0xab6329458701]
def codeGroup18 : List ℕ := [0xab6519834072, 0xab6529801734, 0xab6529834701, 0xab6549871032, 0xab6549872301, 0xab6789134052]
def codeGroup19 : List ℕ := [0xab6789201534, 0xab6789234501, 0xab6789451032, 0xab6789452301, 0xab8913456072, 0xab8915634072]
def codeGroup20 : List ℕ := [0xab8920134756, 0xab8920451736, 0xab8923456701, 0xab8925601734, 0xab8925634701, 0xab8945671032]
def codeGroup21 : List ℕ := [0xab8945672301, 0xab8967134052, 0xab8967201534, 0xab8967234501, 0xab8967451032, 0xab8967452301]

def terminalCodes : List ℕ :=
  codeGroup00 ++ codeGroup01 ++ codeGroup02 ++ codeGroup03 ++ codeGroup04 ++ codeGroup05 ++
  codeGroup06 ++ codeGroup07 ++ codeGroup08 ++ codeGroup09 ++ codeGroup10 ++ codeGroup11 ++
  codeGroup12 ++ codeGroup13 ++ codeGroup14 ++ codeGroup15 ++ codeGroup16 ++ codeGroup17 ++
  codeGroup18 ++ codeGroup19 ++ codeGroup20 ++ codeGroup21

def pairCheck (a b : ℕ) :=
  if a ≤ b then
    PortColors.walkCheck 12 a b (circles 12 [a,b]) && faceCheck 12 a b
  else circles 12 [a,b] == circles 12 [b,a]

def codeCheck (a : ℕ) := terminalCodes.all (pairCheck a)

theorem pack_known (a : ℕ) (h : a ∈ terminalCodes) :
    pack (PortColors.partner (n := 12) a) = a := by
  have all : terminalCodes.all (fun a => pack (PortColors.partner (n := 12) a) == a) = true := by
    decide +kernel
  exact beq_iff_eq.mp ((List.all_eq_true.mp all) a h)

theorem bound_known (a : ℕ) (h : a ∈ terminalCodes) (i : Fin 12) : mate a i < 12 := by
  have all : terminalCodes.all (fun a => decide (∀ j : Fin 12, mate a j < 12)) = true := by decide +kernel
  exact (of_decide_eq_true ((List.all_eq_true.mp all) a h)) i

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
