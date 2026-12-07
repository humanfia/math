import Submission.Lib.GridBridgeMovies.BandAppend

namespace Submission.Lib.GridBridgeMovies.Bands

open Function Set Equiv Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

namespace Fold

variable {A C R : Type*} {n k : ℕ} (D : Incidence C R)

def owner (m : Track C) : R := D.markRow m.2 m.1

theorem by_owner {m l : Track C} (ho : owner D m = owner D l) (he : m.2 = l.2) : m = l := by
  rcases m with ⟨c,b⟩
  rcases l with ⟨a,s⟩
  change b = s at he
  subst s
  exact Prod.ext ((D.markRow b).injective ho) rfl

def index (r : A ≃ Fin n) (i : A) : ℤ := (r i).val

theorem index_inj (r : A ≃ Fin n) : Injective (index r) := by
  intro a b eq
  apply r.injective
  apply Fin.ext
  exact Int.ofNat_inj.mp eq

def old (r : A ≃ Fin n) (i : A) : ℝ := ((4 * index r i : ℤ) : ℝ)

theorem old_inj (r : A ≃ Fin n) : Injective (old r) := by
  intro a b he
  apply index_inj r
  have hh : 4 * index r a = 4 * index r b := Int.cast_injective (α := ℝ) he
  omega

theorem old_refines (r : A ≃ Fin n) : Refines (old r) r := by
  intro a b hl
  have h : 4 * index r a < 4 * index r b := Int.cast_lt.mp hl
  change (r a).val < (r b).val
  unfold index at h
  omega

variable (r : BandAxis R C k ≃ Fin n)

def capIndex (m : Track C) : ℤ := index r (.inl (owner D m))

theorem capIndex_inj {m l : Track C} (h : capIndex D r m = capIndex D r l) :
    owner D m = owner D l := Sum.inl.inj (index_inj r h)

def flag (b : Bool) : ℤ := if b then 1 else 0

def newX (m : Track C) : ℝ := ((4 * (n + capIndex D r m) + flag m.2 : ℤ) : ℝ)

def newY (m : Track C) : ℝ := ((4 * capIndex D r m + (2 * flag m.2 - 1) : ℤ) : ℝ)

theorem flag_bounds (b : Bool) : 0 ≤ flag b ∧ flag b ≤ 1 := by cases b <;> decide

theorem flag_inj : Injective flag := by rintro (_|_) (_|_) h <;> simp_all [flag]

theorem newX_inj : Injective (newX D r) := by
  intro a b he
  have h : 4 * ((n : ℤ) + capIndex D r a) + flag a.2 =
      4 * ((n : ℤ) + capIndex D r b) + flag b.2 := Int.cast_injective (α := ℝ) he
  have ha := flag_bounds a.2
  have hb := flag_bounds b.2
  exact by_owner D (capIndex_inj D r (by omega)) (flag_inj (by omega))

theorem newY_inj : Injective (newY D r) := by
  intro a b he
  have h : 4 * capIndex D r a + (2 * flag a.2 - 1) =
      4 * capIndex D r b + (2 * flag b.2 - 1) := Int.cast_injective (α := ℝ) he
  have ha := flag_bounds a.2
  have hb := flag_bounds b.2
  exact by_owner D (capIndex_inj D r (by omega)) (flag_inj (by omega))

theorem old_lt_newX (c : A ≃ Fin n) (i : A) (m : Track C) : old c i < newX D r m := by
  apply Int.cast_lt.mpr
  have hi := (c i).isLt
  have hm := flag_bounds m.2
  unfold capIndex index
  omega

theorem newY_fresh (a : BandAxis R C k) (m : Track C) : old r a ≠ newY D r m := by
  intro he
  have h : 4 * index r a = 4 * capIndex D r m + (2 * flag m.2 - 1) := Int.cast_injective (α := ℝ) he
  have hb := flag_bounds m.2
  omega

theorem old_gap (m : Track C) (a : BandAxis R C k) :
    ¬ strictlyBetween (old r (.inl (owner D m))) (old r a) (newY D r m) := by
  unfold strictlyBetween old newY
  change ¬ (((4 * capIndex D r m : ℤ) : ℝ) < _ ∧ _ < _ ∨ _ < _ ∧ _ < _)
  norm_cast
  have h := flag_bounds m.2
  have e : index r (.inl (owner D m)) = capIndex D r m := rfl
  omega

theorem new_gap (m l : Track C) :
    ¬ strictlyBetween (old r (.inl (owner D m))) (newY D r l) (newY D r m) := by
  unfold strictlyBetween old newY
  change ¬ (((4 * capIndex D r m : ℤ) : ℝ) < _ ∧ _ < _ ∨ _ < _ ∧ _ < _)
  norm_cast
  have h := flag_bounds m.2
  have e : index r (.inl (owner D m)) = capIndex D r m := rfl
  omega

/-- Place the new columns in consecutive pairs far to the right. The two
new rows straddle their old cap row, with no intervening row level. -/
theorem place [Fintype C] {N : ℕ+} (c : BandAxis C C k ≃ Fin N.val)
    (r : BandAxis R C k ≃ Fin N.val) :
    ∃ H, Relation.EqvGen Move ((diagram D k).grid c r) H ∧
      Placed H (positioned (diagram D (k+1)) (extend (old c) (newX D r))
        (extend (old r) (newY D r))) := by
  let p := capMark D (old c) (old r)
  let q (m : Track C) := (newX D r m,newY D r m)
  let M := positioned (diagram D k) (old c) (old r)
  have fresh : Batch.Fresh Prod.snd p q M := by
    refine ⟨endpoint D _ _,capMark_injective D (old_inj c) (old_inj r),?_,?_,newX_inj D r,newY_inj D r⟩
    · rintro m b ⟨_,⟨i,rfl⟩,he⟩
      exact (old_lt_newX D r c i m).ne he
    · rintro m b ⟨_,⟨i,rfl⟩,he⟩
      exact newY_fresh D r _ m he
  have initial := placed_ranked (diagram D k) c r (old_inj c) (old_inj r) (old_refines c) (old_refines r)
  rw [picture_append D _ _ (old_inj r)]
  apply Batch.fold fresh initial _ (new_gap D r)
  rintro m b _ ⟨i,rfl⟩
  exact old_gap D r m _

end Fold

end Submission.Lib.GridBridgeMovies.Bands
