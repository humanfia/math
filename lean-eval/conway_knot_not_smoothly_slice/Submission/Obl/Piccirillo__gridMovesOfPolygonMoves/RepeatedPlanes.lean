import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.RulerIndependence

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set Function

namespace HeightRanks

/-- Resolve a repeated height into strictly increasing heights ending at its
original value. Every last index of a block retains its original height. -/
private noncomputable def spread (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => if z 0 = z 1 then z 0 - 1 else z 0
  | i+1 => if z (i+1) = z (i+2) then (spread z i + z (i+1))/2 else z (i+1)

private theorem spread_bounds {z : ℕ → ℝ} (mon : Monotone z) (i : ℕ) :
    spread z i ≤ z i ∧ spread z i < z (i+1) := by
  induction i with
  | zero =>
    rw [spread]
    split_ifs with eq
    · constructor <;> linarith
    · exact ⟨le_rfl,lt_of_le_of_ne (mon (Nat.le_succ _)) eq⟩
  | succ i ih =>
    rw [spread]
    split_ifs with eq
    · constructor <;> linarith [ih.2]
    · exact ⟨le_rfl,lt_of_le_of_ne (mon (Nat.le_succ _)) eq⟩

private theorem spread_strict {z : ℕ → ℝ} (mon : Monotone z) : StrictMono (spread z) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have lt := (spread_bounds mon i).2
  change spread z i < (if z (i+1) = z (i+2) then (spread z i + z (i+1))/2 else z (i+1))
  split <;> linarith

private theorem spread_last {z : ℕ → ℝ} {i : ℕ} (h : z i < z (i+1)) : spread z i = z i := by
  cases i <;> simp [spread,h.ne]

private theorem block_end {z : ℕ → ℝ} (mon : Monotone z) (unbounded : ∀ i, ∃ j, z i < z j) (i : ℕ) :
    ∃ j, z j=z i ∧ z j<z (j+1) := by
  classical
  let m := Nat.find (unbounded i)
  have lt : z i < z m := Nat.find_spec (unbounded i)
  have im := mon.reflect_lt lt
  have prev : ¬z i < z (m-1) := Nat.find_min (unbounded i) (by change m-1 < m; omega)
  refine ⟨m-1,le_antisymm (le_of_not_gt prev) (mon (by omega)),?_⟩
  rw [show m-1+1=m by omega]
  exact (le_of_not_gt prev).trans_lt lt

/-- Approach any weak ruler at a fixed configuration, also when several
separately indexed planes converge to one occupied height. -/
theorem stationary_limit {V : Type*} [Fintype V] [Nonempty V] (A : SliceFrame V)
    (z : ℕ → ℝ) (mon : Monotone z) (unbounded : ∀ i, ∃ j, z i < z j)
    (rep : ∀ v, ∃ i, z i=A.normal (A.pos v)) :
    ∃ (B : SliceFrame V) (L : B.Limit), A.Compatible B ∧ B.cycle.next=A.cycle.next ∧ B.pos=A.pos ∧
      L.normal=A.normal ∧ L.height=z := by
  classical
  have lasts (v : V) : ∃ j, z j=A.normal (A.pos v) ∧ z j < z (j+1) := by
    obtain ⟨i,hi⟩ := rep v
    obtain ⟨j,hj,lt⟩ := block_end mon unbounded i
    exact ⟨j,hj.trans hi,lt⟩
  choose j hj lt using lasts
  let C : SlicedCycle V := {
    next := A.cycle.next, long := A.cycle.long, level := j
    sloped := fun v eq => (A.fixedLimit A.height A.increasing.monotone A.at_vertex).sloped v
      ((hj _).symm.trans ((congrArg z eq).trans (hj _))) }
  let B : SliceFrame V := {
    cycle := C, pos := A.pos, embedded := A.embedded, normal := A.normal, transverse := A.transverse
    height := spread z, increasing := spread_strict mon
    at_vertex := fun v => (spread_last (lt v)).trans (hj v) }
  exact ⟨B,B.fixedLimit z mon hj,A.compatible_rulers B rfl rfl rfl,rfl,rfl,rfl,rfl⟩

end HeightRanks
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
