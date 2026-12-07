-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Sites.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Eliminate

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Sites.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

/-- First pivot removing this generator. Survivors have the terminal index. -/
def Stage.retire (S : Stage) (i : ℕ) : ℕ :=
  let tag := S.role i
  if tag = 0 then S.count else if tag % 2 = 1 then tag/2 else (tag-2)/2

abbrev Stage.Site (S : Stage) (j : ℕ) := {i : Fin S.size // j ≤ S.retire i.val}

def Stage.siteId {S : Stage} {j : ℕ} (x : S.Site j) : ℕ := x.val.val

theorem Stage.siteId_inj {S : Stage} {j : ℕ} (x y : S.Site j) :
    S.siteId x = S.siteId y → x = y := fun h => Subtype.ext (Fin.ext h)

def Stage.keepSite (S : Stage) (j : ℕ) (x : S.Site (j+1)) : S.Site j :=
  ⟨x.val,le_trans (Nat.le_succ j) x.property⟩

theorem Stage.Certified.pivot_roles {S : Stage} (C : S.Certified) (j : ℕ) (hj : j < S.count) :
    S.role (S.pivot j).lower = 2*j+2 ∧ S.role (S.pivot j).upper = 2*j+1 ∧
      S.matching (S.pivot j).lower = S.matching (S.pivot j).upper ∧
      S.vertex (S.pivot j).lower + 256 = S.vertex (S.pivot j).upper ∧
      (S.pivot j).lower < S.size ∧ (S.pivot j).upper < S.size :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (C.pivots j hj)).1

theorem Stage.Certified.pivot_indices {S : Stage} (C : S.Certified) (j : ℕ) (hj : j < S.count) :
    S.retire (S.pivot j).lower = j ∧ S.retire (S.pivot j).upper = j ∧
    (S.pivot j).lower ≠ (S.pivot j).upper := by
  obtain ⟨hl,hu,_⟩ := C.pivot_roles j hj
  constructor
  · have nz : 2*j+2 ≠ 0 := by omega
    have ne : (2*j+2)%2 ≠ 1 := by omega
    simp only [Stage.retire,hl,nz,ne,ite_false]
    omega
  constructor
  · have nz : 2*j+1 ≠ 0 := by omega
    have odd : (2*j+1)%2 = 1 := by omega
    simp only [Stage.retire,hu,nz,ite_false,odd,ite_true]
    omega
  · intro he
    rw [he] at hl
    omega

/-- From the role at a site one can recover its unique disappearing pair. -/
theorem Stage.Certified.later_iff {S : Stage} (C : S.Certified) (j : ℕ) (hj : j < S.count)
    (x : S.Site j) : j+1 ≤ S.retire (S.siteId x) ↔
      S.siteId x ≠ (S.pivot j).lower ∧ S.siteId x ≠ (S.pivot j).upper := by
  have hp := C.pivot_indices j hj
  constructor
  · intro h
    constructor
    · intro e; rw [e,hp.1] at h; omega
    · intro e; rw [e,hp.2.1] at h; omega
  · rintro ⟨lo,up⟩
    have alive : j ≤ S.retire (S.siteId x) := x.property
    by_contra hn
    have eq : S.retire (S.siteId x) = j := by omega
    have h := C.roles _ x.val.isLt
    change S.roleCheck (S.siteId x) = true at h
    by_cases hz : S.role (S.siteId x) = 0
    · simp [Stage.retire,hz] at eq
      omega
    · by_cases odd : S.role (S.siteId x) % 2 = 1
      · simp only [Stage.retire,hz,ite_false,odd,ite_true] at eq
        simp only [Stage.roleCheck,hz,ite_false,odd,ite_true,decide_eq_true_eq,eq] at h
        exact up h.2.symm
      · simp only [Stage.retire,hz,ite_false,odd] at eq
        simp only [Stage.roleCheck,hz,ite_false,odd,decide_eq_true_eq,eq] at h
        exact lo h.2.symm

def Stage.Certified.lowSite {S : Stage} (C : S.Certified) (j : ℕ) (hj : j < S.count) : S.Site j :=
  ⟨⟨(S.pivot j).lower,(C.pivot_roles j hj).2.2.2.2.1⟩,(C.pivot_indices j hj).1.ge⟩

def Stage.Certified.highSite {S : Stage} (C : S.Certified) (j : ℕ) (hj : j < S.count) : S.Site j :=
  ⟨⟨(S.pivot j).upper,(C.pivot_roles j hj).2.2.2.2.2⟩,(C.pivot_indices j hj).2.1.ge⟩

/-- Coordinate partition for a single signed edit. The continuing sites
retain their original numerical identifiers. -/
def Stage.Certified.numbering {S : Stage} (C : S.Certified) (j : ℕ) (hj : j < S.count) :
    S.Site (j+1) ⊕ Unit ⊕ Unit ≃ S.Site j where
  toFun := Sum.elim (S.keepSite j) (Sum.elim (fun _ => C.lowSite j hj) (fun _ => C.highSite j hj))
  invFun x := if hl : S.siteId x = (S.pivot j).lower then .inr (.inl ())
    else if hu : S.siteId x = (S.pivot j).upper then .inr (.inr ())
    else .inl ⟨x.val,(C.later_iff j hj x).2 ⟨hl,hu⟩⟩
  left_inv := by
    intro x
    rcases x with x | (u | u)
    · have h := (C.later_iff j hj (S.keepSite j x)).1 x.property
      dsimp only [Sum.elim]
      rw [dite_eq_right h.1,dite_eq_right h.2]
      rfl
    · cases u
      dsimp only [Sum.elim]
      have eq : S.siteId (C.lowSite j hj) = (S.pivot j).lower := rfl
      rw [dite_eq_left eq]
    · cases u
      dsimp only [Sum.elim]
      have ne : S.siteId (C.highSite j hj) ≠ (S.pivot j).lower := (C.pivot_indices j hj).2.2.symm
      have eq : S.siteId (C.highSite j hj) = (S.pivot j).upper := rfl
      rw [dite_eq_right ne,dite_eq_left eq]
  right_inv := by
    intro x
    dsimp only
    by_cases hl : S.siteId x = (S.pivot j).lower
    · rw [dite_eq_left hl]
      exact S.siteId_inj _ _ hl.symm
    · rw [dite_eq_right hl]
      by_cases hu : S.siteId x = (S.pivot j).upper
      · rw [dite_eq_left hu]
        exact S.siteId_inj _ _ hu.symm
      · rw [dite_eq_right hu]
        rfl

theorem Stage.Certified.terminal {S : Stage} (C : S.Certified) (i : Fin S.size) :
    S.count ≤ S.retire i.val ↔ S.role i.val = 0 := by
  by_cases h : S.role i.val = 0
  · simp [Stage.retire,h]
  · have r := C.roles _ i.isLt
    by_cases odd : S.role i.val % 2 = 1
    · simp [Stage.roleCheck,h,odd] at r
      simp [Stage.retire,h,odd,r.1.not_ge]
    · simp [Stage.roleCheck,h,odd] at r
      simp [Stage.retire,h,odd,r.1.not_ge]

def Stage.hom (S : Stage) (i : ℕ) : ℤ := (((S.vertex i / 256) % 256 : ℕ) : ℤ) - 64

def Stage.quantum (S : Stage) (i : ℕ) : ℤ := ((S.vertex i % 256 : ℕ) : ℤ) - 64

theorem Stage.Certified.pivot_grading {S : Stage} (C : S.Certified) (j : ℕ) (hj : j < S.count) :
    S.hom (S.pivot j).lower + 1 = S.hom (S.pivot j).upper ∧
    S.quantum (S.pivot j).lower = S.quantum (S.pivot j).upper := by
  obtain ⟨_,_,hm,hv,_⟩ := C.pivot_roles j hj
  unfold Stage.matching at hm
  simp only [Nat.shiftRight_eq_div_pow] at hm
  change S.vertex (S.pivot j).lower / 65536 = S.vertex (S.pivot j).upper / 65536 at hm
  unfold Stage.hom Stage.quantum
  omega

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
