-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Degrees.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalRows

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

def stateHom (A B : Disk) (a : BasisState) := (A.vertex a.left).hom + (B.vertex a.right).hom

def circleCount (n : ℕ) (A B : Disk) (a : BasisState) :=
  (reader n).count (A.vertex a.left).matching (B.vertex a.right).matching

def stateQuantum (n : ℕ) (A B : Disk) (a : BasisState) := (A.vertex a.left).quantum +
  (B.vertex a.right).quantum + (circleCount n A B a : ℤ) - 2*(pop a.label : ℤ)

theorem grade_iff (n : ℕ) (A B : Disk) (a : BasisState) (h q : ℤ) :
    grade n A B a h q = true ↔
      (stateHom A B a = h ∧ a.label < 2^(circleCount n A B a)) ∧ stateQuantum n A B a = q := by
  simp only [grade,Reader.grade,stateHom,circleCount,stateQuantum,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]

def stepDegree (A : Disk) (i : ℕ) :=
  (A.incoming i).all fun t => (A.vertex t.src).hom + 1 == (A.vertex i).hom

def rowDegree (A B : Disk) (z : BasisState) := stepDegree A z.left && stepDegree B z.right

def markDegree (A : Disk) := A.mark.all fun t => (A.vertex t.src).hom == 0

private theorem noRead (n : ℕ) (A : Disk) (i b : ℕ) (ts : List Term)
    (no : ∀ t ∈ ts, t.src ≠ i) :
    diskRead n A i b ts = 0 := by
  funext c
  have empty : (ts.filter fun t => t.src == i) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    simp [no t ht]
  simp [diskRead,SemanticDisk.entries,SemanticDisk.terms,empty]

private theorem stepRead (n : ℕ) (A : Disk) (i j : ℕ) (good : stepDegree A j = true)
    (h : (A.vertex i).hom + 1 ≠ (A.vertex j).hom) :
    diskRead n A i (A.vertex j).matching (A.incoming j) = 0 := by
  apply noRead
  intro t ht eq
  have e := beq_iff_eq.mp ((List.all_eq_true.mp good) t ht)
  exact h (eq ▸ e)

private theorem markRead (n : ℕ) (A : Disk) (i : ℕ) (good : markDegree A = true)
    (h : (A.vertex i).hom ≠ 0) : diskRead n A i A.oriented A.mark = 0 := by
  apply noRead
  intro t ht eq
  exact h (eq ▸ beq_iff_eq.mp ((List.all_eq_true.mp good) t ht))

theorem valueD_hom (n : ℕ) (A B : Disk) (z a : BasisState) (good : rowDegree A B z = true)
    (h : stateHom A B a + 1 ≠ stateHom A B z) : valueD n A B z a = 0 := by
  simp only [rowDegree,Bool.and_eq_true] at good
  unfold stateHom at h
  let b := (A.vertex z.left).matching
  let s := (B.vertex z.right).matching
  let m := sourceShape A B a b s
  have zeroLeft : m.trace n a.label z.label (diskRead n A a.left b (A.incoming z.left))
      (fun _ => if a.right = z.right then 1 else 0) = 0 := by
    by_cases hr : a.right = z.right
    · rw [hr] at h
      have zero := stepRead n A a.left z.left good.1 (by omega)
      simp [b,zero,Matchings.trace]
    · simp [hr,Matchings.trace]
  have zeroRight : m.trace n a.label z.label (fun _ => if a.left = z.left then (signAt A z.left : ℂ) else 0)
      (diskRead n B a.right s (B.incoming z.right)) = 0 := by
    by_cases hl : a.left = z.left
    · rw [hl] at h
      have zero := stepRead n B a.right z.right good.2 (by omega)
      simp [s,zero,Matchings.trace]
    · simp [hl,Matchings.trace]
  exact (congrArg₂ (· + ·) zeroLeft zeroRight).trans (add_zero _)

theorem valueU_hom (n : ℕ) (A B : Disk) (a : BasisState) (ga : markDegree A = true)
    (gb : markDegree B = true) (h : stateHom A B a ≠ 0) : valueU n A B a = 0 := by
  unfold stateHom at h
  by_cases ha : (A.vertex a.left).hom = 0
  · have zero := markRead n B a.right gb (by omega)
    simp [valueU,Matchings.trace,zero]
  · simp [valueU,Matchings.trace,markRead n A a.left ga ha]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
