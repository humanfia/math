import Submission.Lib.GridBridgeMovies.BandMovie
import Submission.Lib.GridBridgeMovies.Batch

namespace Submission.Lib.GridBridgeMovies.Bands

open Set Function Equiv Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

variable {B C R : Type*} {k : ℕ} (D : Incidence C R)

/-- The same levels after putting an additional band just before the upper caps. -/
def keep : BandAxis B C k → BandAxis B C (k+1)
  | .inl b => .inl b
  | .inr (j,m) => .inr (j.castSucc,m)

def added (m : Track C) : BandAxis B C (k+1) := .inr (Fin.last k,m)

def extend (old : BandAxis B C k → ℝ) (new : Track C → ℝ) : BandAxis B C (k+1) → ℝ
  | .inl b => old (.inl b)
  | .inr (j,m) => Fin.lastCases (new m) (fun i => old (.inr (i,m))) j

theorem extend_keep (old : BandAxis B C k → ℝ) (new : Track C → ℝ) (a) :
    extend old new (keep a) = old a := by
  rcases a with a | ⟨i,m⟩ <;> simp [keep,extend]

theorem extend_added (old : BandAxis B C k → ℝ) (new : Track C → ℝ) (m) :
    extend old new (added m) = new m := by simp [extend,added]

theorem axis_cases (a : BandAxis B C (k+1)) : (∃ b, a = keep b) ∨ (∃ m, a = added m) := by
  rcases a with b | ⟨j,m⟩
  · exact .inl ⟨.inl b,rfl⟩
  · induction j using Fin.lastCases with
    | last => exact .inr ⟨m,rfl⟩
    | cast i => exact .inl ⟨.inr (i,m),rfl⟩

theorem keep_injective : Injective (keep : BandAxis B C k → _) := by
  rintro (a|⟨i,m⟩) (b|⟨j,n⟩) eq <;> simp_all [keep]

theorem extend_injective (old : BandAxis B C k → ℝ) (new : Track C → ℝ)
    (ho : Injective old) (hn : Injective new) (fresh : ∀ a m, old a ≠ new m) :
    Injective (extend old new) := by
  intro a b eq
  rcases axis_cases a with ⟨a,rfl⟩ | ⟨m,rfl⟩ <;>
    rcases axis_cases b with ⟨b,rfl⟩ | ⟨n,rfl⟩ <;>
    simp only [extend_keep,extend_added] at eq
  · exact congrArg keep (ho eq)
  · exact (fresh _ _ eq).elim
  · exact (fresh _ _ eq.symm).elim
  · exact congrArg added (hn eq)

theorem colAt_cast (j : Fin (k+1)) (m : Track C) : colAt j.castSucc m = keep (colAt j m) := by
  induction j using Fin.cases with
  | zero => rfl
  | succ i => rw [Fin.castSucc_succ,colAt_succ,colAt_succ]; rfl

theorem rowAt_cast (j : Fin k) (m : Track C) :
    rowAt D j.castSucc.castSucc m = keep (rowAt D j.castSucc m) := by
  rw [rowAt_castSucc,rowAt_castSucc]; rfl

theorem endpoint (x : BandAxis C C k → ℝ) (y : BandAxis R C k → ℝ) (m : Track C) :
    (x (colAt (Fin.last k) m),y (.inl (D.markRow m.2 m.1))) ∈ positioned (diagram D k) x y m.2 :=
  ⟨colAt (Fin.last k) m,by dsimp only; rw [diagram_mark,mark_colAt,rowAt_last]⟩

def capMark (x : BandAxis C C k → ℝ) (y : BandAxis R C k → ℝ) (m : Track C) : ℝ × ℝ :=
  (x (colAt (Fin.last k) m),y (.inl (D.markRow m.2 m.1)))

theorem capMark_injective {x : BandAxis C C k → ℝ} {y : BandAxis R C k → ℝ}
    (hx : Injective x) (hy : Injective y) : Injective (capMark D x y) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ he
  have right := Sum.inl.inj (hy (congrArg Prod.snd he))
  have left : colAt (Fin.last k) (a,s) = colAt (Fin.last k) (b,t) := hx (congrArg Prod.fst he)
  cases k with
  | zero =>
    have col : a = b := Sum.inl.inj left
    subst b
    by_cases st : s = t
    · rw [st]
    · have opp : t = !s := by cases s <;> cases t <;> simp_all
      exact (D.mark_ne s a (opp ▸ right)).elim
  | succ k =>
    rw [← Fin.succ_last,colAt_succ,colAt_succ] at left
    exact congrArg Prod.snd (Sum.inr.inj left)

private theorem picture_as_edges (x : BandAxis C C k → ℝ) (y : BandAxis R C k → ℝ)
    (b : Bool) (w : ℝ × ℝ) : w ∈ positioned (diagram D k) x y b ↔
      (∃ (j : Fin (k+1)) (c : C), w = (x (colAt j (c,b)),y (rowAt D j (c,b)))) ∨
      (∃ (j : Fin k) (c : C), w = (x (.inr (j,c,!b)),y (.inr (j,c,!b)))) := by
  constructor
  · rintro ⟨(c|⟨j,c,s⟩),rfl⟩
    · left
      refine ⟨0,c,?_⟩
      rw [colAt_zero,diagram_mark]
      exact congrArg (fun v => (x (.inl c),y v)) (by simpa only [colAt_zero] using mark_colAt D (0 : Fin (k+1)) (c,b))
    · rcases eq_or_ne s b with rfl | ne
      · left
        refine ⟨j.succ,c,?_⟩
        rw [colAt_succ,diagram_mark]
        exact congrArg (fun v => (x (.inr (j,c,s)),y v)) (by simpa only [colAt_succ] using mark_colAt D j.succ (c,s))
      · have st : s = !b := by cases s <;> cases b <;> simp_all
        subst s
        right
        refine ⟨j,c,?_⟩
        rw [diagram_mark]
        exact congrArg (fun v => (x (.inr (j,c,!b)),y v)) (by simpa only [Bool.not_not] using mark_intermediate D j (c,!b))
  · rintro (⟨j,c,rfl⟩ | ⟨j,c,rfl⟩)
    · exact ⟨colAt j (c,b),by dsimp only; rw [diagram_mark,mark_colAt D j (c,b)]⟩
    · refine ⟨.inr (j,c,!b),?_⟩
      rw [diagram_mark]
      exact congrArg (fun v => (x (.inr (j,c,!b)),y v)) (by simpa only [Bool.not_not] using mark_intermediate D j (c,!b))

/-- Marks which do not touch the upper caps. -/
private def interiorMarks (x : BandAxis C C k → ℝ) (y : BandAxis R C k → ℝ) (b : Bool) (w : ℝ × ℝ) : Prop :=
  (∃ (j : Fin k) (c : C), w = (x (colAt j.castSucc (c,b)),y (.inr (j,c,b)))) ∨
  (∃ (j : Fin k) (c : C), w = (x (.inr (j,c,!b)),y (.inr (j,c,!b))))

private theorem picture_at_caps (x : BandAxis C C k → ℝ) (y : BandAxis R C k → ℝ)
    (b : Bool) (w : ℝ × ℝ) : w ∈ positioned (diagram D k) x y b ↔
      interiorMarks x y b w ∨ ∃ c, w = capMark D x y (c,b) := by
  rw [picture_as_edges]
  constructor
  · rintro (⟨j,c,eq⟩|hi)
    · induction j using Fin.lastCases with
      | last => exact .inr ⟨c,by simpa only [capMark,rowAt_last] using eq⟩
      | cast j => exact .inl (.inl ⟨j,c,by simpa only [rowAt_castSucc] using eq⟩)
    · exact .inl (.inr hi)
  · rintro ((⟨j,c,eq⟩ | hi) | ⟨c,eq⟩)
    · exact .inl ⟨j.castSucc,c,by simpa only [rowAt_castSucc] using eq⟩
    · exact .inr hi
    · exact .inl ⟨Fin.last k,c,by simpa only [capMark,rowAt_last] using eq⟩

private theorem cap_extend (x : BandAxis C C k → ℝ) (y : BandAxis R C k → ℝ)
    (u v : Track C → ℝ) (m : Track C) :
    capMark D (extend x u) (extend y v) m = (u m, (capMark D x y m).2) := by
  unfold capMark
  rw [← Fin.succ_last,colAt_succ]
  exact Prod.ext (extend_added x u m) (extend_keep y v (.inl _))

theorem extend_inr_cast (x : BandAxis B C k → ℝ) (u : Track C → ℝ) (j : Fin k) (m : Track C) :
    extend x u (.inr (j.castSucc,m)) = x (.inr (j,m)) := extend_keep x u (.inr (j,m))

theorem extend_inr_last (x : BandAxis B C k → ℝ) (u : Track C → ℝ) (m : Track C) :
    extend x u (.inr (Fin.last k,m)) = u m := extend_added x u m

private theorem interior_extend (x : BandAxis C C k → ℝ) (y : BandAxis R C k → ℝ)
    (u v : Track C → ℝ) (b : Bool) (w : ℝ × ℝ) :
    interiorMarks (extend x u) (extend y v) b w ↔
      interiorMarks x y b w ∨ (∃ c, w = ((capMark D x y (c,b)).1,v (c,b))) ∨
        ∃ c, w = (u (c,!b),v (c,!b)) := by
  unfold interiorMarks
  constructor
  · rintro (⟨j,c,he⟩|⟨j,c,he⟩)
    · induction j using Fin.lastCases with
      | last => exact .inr (.inl ⟨c,by simpa only [colAt_cast,extend_keep,capMark,extend_inr_last] using he⟩)
      | cast j => exact .inl (.inl ⟨j,c,by simpa only [colAt_cast,extend_keep,extend_inr_cast] using he⟩)
    · induction j using Fin.lastCases with
      | last => exact .inr (.inr ⟨c,by simpa only [extend_inr_last] using he⟩)
      | cast j => exact .inl (.inr ⟨j,c,by simpa only [extend_inr_cast] using he⟩)
  · rintro ((⟨j,c,he⟩|⟨j,c,he⟩)|⟨c,he⟩|⟨c,he⟩)
    · exact .inl ⟨j.castSucc,c,by simpa only [colAt_cast,extend_keep,extend_inr_cast] using he⟩
    · exact .inr ⟨j.castSucc,c,by simpa only [extend_inr_cast] using he⟩
    · exact .inl ⟨Fin.last k,c,by simpa only [colAt_cast,extend_keep,capMark,extend_inr_last] using he⟩
    · exact .inr ⟨Fin.last k,c,by simpa only [extend_inr_last] using he⟩

theorem picture_append [Fintype C] (x : BandAxis C C k → ℝ) (y : BandAxis R C k → ℝ)
    (hy : Injective y) (u v : Track C → ℝ) :
    positioned (diagram D (k+1)) (extend x u) (extend y v) =
      Batch.picture Prod.snd (capMark D x y) (fun m => (u m,v m))
        (positioned (diagram D k) x y) Finset.univ := by
  funext b
  ext w
  rw [picture_at_caps,interior_extend D]
  simp only [cap_extend,Batch.picture,mem_ofPred_eq,Finset.mem_univ,true_implies,true_and,
    picture_at_caps]
  have distinct (hi : interiorMarks x y b w) (m : Track C) : w ≠ capMark D x y m := by
    rcases hi with ⟨j,c,rfl⟩|⟨j,c,rfl⟩ <;>
      exact fun eq => Sum.inr_ne_inl (hy (congrArg Prod.snd eq))
  have pieces : (∃ m : Track C, Batch.piece Prod.snd (capMark D x y) (fun m => (u m,v m)) m b w) ↔
      (∃ c, w = (u (c,b),(capMark D x y (c,b)).2)) ∨
      (∃ c, w = ((capMark D x y (c,b)).1,v (c,b))) ∨ ∃ c, w = (u (c,!b),v (c,!b)) := by
    constructor
    · rintro ⟨⟨c,t⟩,hi⟩
      rcases eq_or_ne t b with rfl | ne
      · rcases (show _ ∨ _ by simpa [Batch.piece] using hi) with hh | hh
        · exact .inl ⟨c,hh⟩
        · exact .inr (.inl ⟨c,hh⟩)
      · have opp : t = !b := by cases t <;> cases b <;> simp_all
        exact .inr (.inr ⟨c,by simpa [Batch.piece,ne,opp] using hi⟩)
    · rintro (⟨c,hi⟩|⟨c,hi⟩|⟨c,hi⟩)
      · exact ⟨(c,b),by simpa [Batch.piece] using Or.inl hi⟩
      · exact ⟨(c,b),by simpa [Batch.piece] using Or.inr hi⟩
      · exact ⟨(c,!b),by simpa [Batch.piece] using hi⟩
  rw [pieces]
  constructor
  · rintro ((hi|ha|hp)|hc)
    · exact .inl ⟨.inl hi,fun m _ => distinct hi m⟩
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr hp))
    · exact .inr (.inl hc)
  · rintro (⟨hi|⟨c,he⟩,fresh⟩ | hc | ha | hp)
    · exact .inl (.inl hi)
    · exact (fresh (c,b) rfl he).elim
    · exact .inr hc
    · exact .inl (.inr (.inl ha))
    · exact .inl (.inr (.inr hp))

end Submission.Lib.GridBridgeMovies.Bands
