-- Adapted from LOT o145, 3022beb4 at 3022beb42a1d, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TerminalCharts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup00
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PairGroup21

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

private theorem both_checks {a b : ℕ} (ha : a ∈ terminalCodes) (hb : b ∈ terminalCodes) :
    pairCheck a b = true := by
  have good : terminalCodes.all codeCheck = true := by
    simp only [terminalCodes, List.all_append,
      codeGroup00_ok, codeGroup01_ok, codeGroup02_ok, codeGroup03_ok, codeGroup04_ok, codeGroup05_ok,
      codeGroup06_ok, codeGroup07_ok, codeGroup08_ok, codeGroup09_ok, codeGroup10_ok, codeGroup11_ok,
      codeGroup12_ok, codeGroup13_ok, codeGroup14_ok, codeGroup15_ok, codeGroup16_ok, codeGroup17_ok,
      codeGroup18_ok, codeGroup19_ok, codeGroup20_ok, codeGroup21_ok, Bool.and_self]
  have h := (List.all_eq_true.mp good) a ha
  exact (List.all_eq_true.mp (show terminalCodes.all (pairCheck a) = true from h)) b hb

open PortColors

private theorem spec_perm_edges {α : Type*} {n : ℕ} {es fs : List (Fin n × Fin n)}
    {ps : List α} {mask : α → ℕ} (hs : es.Perm fs)
    (h : Specification es ps mask) : Specification fs ps mask where
  width := h.width
  index_lt := h.index_lt
  rep_lt := h.rep_lt
  index_rep := h.index_rep
  bits := h.bits
  edge := List.all_eq_true.mpr fun e he => List.all_eq_true.mp h.edge e (hs.mem_iff.mpr he)
  path := by
    intro i
    let c (j : Fin n) := (roots fs).getD j j
    have cf : Constant (roots fs) c := fun _ _ eq => eq
    have ce : Constant (roots es) c := (constant_roots es c).mpr
      (fun e he => (constant_roots fs c).mp cf e (hs.mem_iff.mp he))
    exact ce i (h.rep (h.owner i)) (h.path i)

private theorem swapped_spec {n a b : ℕ} (sym : circles n [a,b] = circles n [b,a])
    (h : Specification (edges n [b,a]) (circles n [b,a]) id) :
    Specification (edges n [a,b]) (circles n [a,b]) id := by
  rw [sym]
  apply spec_perm_edges _ h
  simp [edges,List.perm_append_comm]

private theorem swapped_components (n : ℕ) (es fs : List (ℕ × ℕ)) :
    DiskReplay.components n (es++fs) = DiskReplay.components n (fs++es) := by
  have E (z : ℕ) : (es++fs).foldl (fun v (p : ℕ × ℕ) =>
      v ||| (1 <<< (n*p.1+p.2)) ||| (1 <<< (n*p.2+p.1))) z =
      (fs++es).foldl (fun v (p : ℕ × ℕ) =>
      v ||| (1 <<< (n*p.1+p.2)) ||| (1 <<< (n*p.2+p.1))) z := by
    let f (v : ℕ) (p : ℕ × ℕ) := v ||| (1 <<< (n*p.1+p.2)) ||| (1 <<< (n*p.2+p.1))
    have : RightCommutative f := ⟨by
      intro a b c
      simp only [f]
      ac_rfl⟩
    exact (List.perm_append_comm (l₁ := es) (l₂ := fs)).foldl_eq (f := f) z
  unfold DiskReplay.components DiskReplay.connectivity
  simp only [E]

private theorem swap_face {n a b : ℕ} (sym : circles n [a,b] = circles n [b,a]) :
    faceCheck n a b = faceCheck n b a := by
  unfold faceCheck
  rw [sym,swapped_components]


private theorem ordered_geometry {a b : ℕ} (ha : a ∈ terminalCodes) (hb : b ∈ terminalCodes)
    (hle : a ≤ b) :
    Specification (edges 12 [a,b]) (circles 12 [a,b]) id ∧ faceCheck 12 a b = true := by
  have h := both_checks ha hb
  simp only [pairCheck,ite_eq_left hle,Bool.and_eq_true] at h
  exact ⟨specification_of_walkCheck (bound_known a ha) (bound_known b hb) h.1,h.2⟩

/-- Swapping the two disks preserves the port equivalence relation and the
Warshall matrix. The reverse order only needs the same list of circle masks. -/
private theorem terminal_geometry {a b : ℕ} (ha : a ∈ terminalCodes) (hb : b ∈ terminalCodes) :
    Specification (edges 12 [a,b]) (circles 12 [a,b]) id ∧ faceCheck 12 a b = true := by
  by_cases le : a ≤ b
  · exact ordered_geometry ha hb le
  · have h := both_checks ha hb
    simp only [pairCheck,ite_eq_right le,beq_iff_eq] at h
    have rev := ordered_geometry hb ha (by omega)
    exact ⟨swapped_spec h rev.1,(swap_face h).trans rev.2⟩

theorem terminal_pair {a b : ℕ} (ha : a ∈ terminalCodes) (hb : b ∈ terminalCodes) :
    PortColors.Specification (PortColors.edges 12 [a,b]) (circles 12 [a,b]) id :=
  (terminal_geometry ha hb).1

theorem terminal_faces {a b : ℕ} (ha : a ∈ terminalCodes) (hb : b ∈ terminalCodes) :
    faceCheck 12 a b = true :=
  (terminal_geometry ha hb).2

theorem terminal_chart {a b : ℕ} (ha : a ∈ terminalCodes) (hb : b ∈ terminalCodes) :
    finalChart (PortColors.partner (n := 12) a) (PortColors.partner b) =
      maskChart 12 a b (terminal_pair ha hb) :=
  finalChart_on _ _ _ (pack_known _ ha) (pack_known _ hb) _

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
