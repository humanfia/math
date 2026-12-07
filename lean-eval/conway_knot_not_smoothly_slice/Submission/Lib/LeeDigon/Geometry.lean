-- Adapted from: here:o025
import Submission.Lib.LeeMovieRank

namespace Submission.Lib.LeeDigon

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

def step {m : ℕ} (j : Fin m) : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

theorem step_injective (m : ℕ) : Function.Injective (@step m) := by
  have h (i : Fin m) : step i = finRotate m i := by
    apply Fin.ext
    rw [finRotate_apply]
    change (i.val + 1) % m = (i.val + 1 % m) % m
    exact (Nat.add_mod_mod _ _ _).symm
  simpa only [Function.Injective, h] using (finRotate m).injective

private theorem horizontal_eq {d : Diagram} {s : Resolution d} {j l : Crossing d}
    (h : s j ≠ oriented d j) (hl : l = j ∨ l = step j) {i k : Fin d.strands}
    (hi : atCrossing j i) (hk : atCrossing j k) : circleOf s (l,i) = circleOf s (l,k) := by
  have edge {a b : Fin d.strands} (ha : a.val + 1 = d.word[j].natAbs)
      (hb : b.val = d.word[j].natAbs) : circleOf s (l,a) = circleOf s (l,b) := by
    exact Quot.sound ⟨j, Or.inr ⟨h,ha,hb,hl.elim (fun h => Or.inl ⟨h,h⟩)
      (fun h => Or.inr ⟨congrArg Fin.val h,congrArg Fin.val h⟩)⟩⟩
  rcases hi with hi | hi <;> rcases hk with hk | hk
  · rw [show i = k from Fin.ext (by omega)]
  · exact edge hi hk
  · exact (edge hk hi).symm
  · rw [show i = k from Fin.ext (hi.trans hk.symm)]

/-- A consecutive pair with the same two participating strands. Horizontal smoothing
of both crossings cuts out the middle digon. -/
structure Digon (d : Diagram) where
  first : Crossing d
  second : Crossing d
  consecutive : step first = second
  distinct : first ≠ second
  same : d.word[first].natAbs = d.word[second].natAbs
  strand : Fin d.strands
  hit : atCrossing first strand

namespace Digon

/-- The adjacent inverse pair at the start of a braid word. -/
def front (n : ℕ) (w : List ℤ) (g : ℤ) (hg : g.natAbs < n) :
    Digon ⟨n, g :: -g :: w⟩ where
  first := ⟨0, by simp⟩
  second := ⟨1, by simp⟩
  consecutive := Fin.ext (Nat.mod_eq_of_lt (by simp))
  distinct := fun h => by simpa using congrArg Fin.val h
  same := Int.natAbs_neg g |>.symm
  strand := ⟨g.natAbs,hg⟩
  hit := Or.inr rfl

variable {d : Diagram} (B : Digon d)

def inside (p : Node d) : Prop := p.1 = B.second ∧ atCrossing B.first p.2

theorem second_iff (k : Fin d.strands) : atCrossing B.second k ↔ atCrossing B.first k := by
  simp only [atCrossing, B.same]

theorem next_ne : step B.second ≠ B.second :=
  fun h => B.distinct ((step_injective _ ) (B.consecutive.trans h.symm))

theorem touches {j : Crossing d} (hj : j = B.second ∨ step j = B.second) (k : Fin d.strands) :
    atCrossing j k ↔ atCrossing B.first k := by
  rcases hj with rfl | h
  · exact B.second_iff _
  have he := (step_injective _) (h.trans B.consecutive.symm)
  rw [he]

theorem inside_join {s : Resolution d} (hs₀ : s B.first ≠ oriented d B.first)
    (hs₁ : s B.second ≠ oriented d B.second) {p q : Node d} (h : joined s p q) :
    B.inside p ↔ B.inside q := by
  obtain ⟨j, hj⟩ := h
  rcases hj with ⟨hp,hq,he,hv⟩ | ⟨_, hi, hk, hl⟩
  · replace hq : q.1 = step j := Fin.ext hq
    have not_inside (hl : j = B.second ∨ step j = B.second) (hi : atCrossing B.first p.2) : False := by
      have hit := (B.touches hl _).mpr hi
      rcases hv with hv | hn
      · rcases hl with hl | hl
        · exact hs₁ (hl ▸ hv)
        · have hh := (step_injective _) (hl.trans B.consecutive.symm)
          exact hs₀ (hh ▸ hv)
      exact hn hit
    constructor
    · rintro ⟨hl,hi⟩
      exact (not_inside (Or.inl (hp.symm.trans hl)) hi).elim
    · rintro ⟨hl,hi⟩
      exact (not_inside (Or.inr (hq.symm.trans hl)) (he ▸ hi)).elim
  · have h₁ : p.1 = q.1 ∧ (p.1 = j ∨ p.1 = step j) := by
      rcases hl with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · exact ⟨hp.trans hq.symm, Or.inl hp⟩
      · exact ⟨Fin.ext (hp.trans hq.symm), Or.inr (Fin.ext hp)⟩
    have hh (hp : p.1 = B.second) :=
      B.touches (h₁.2.elim (fun he => Or.inl (he.symm.trans hp))
        (fun he => Or.inr (he.symm.trans hp)))
    constructor
    · rintro ⟨hp,_⟩
      exact ⟨h₁.1.symm.trans hp, (hh hp _).mp (Or.inr hk)⟩
    · rintro ⟨hq,_⟩
      exact ⟨h₁.1.trans hq, (hh (h₁.1.trans hq) _).mp (Or.inl hi)⟩

/-- Exterior saddle maps cannot change the label on the middle circle. -/
theorem exterior_label {s t : Resolution d} (hs₀ : s B.first ≠ oriented d B.first)
    (hs₁ : s B.second ≠ oriented d B.second) (x : Circle s → Bool) (y : Circle t → Bool)
    {j : Crossing d} (hj₀ : j ≠ B.first) (hj₁ : j ≠ B.second)
    (hsad : saddleLabels j ⟨s,x⟩ ⟨t,y⟩) :
    x (circleOf s (B.second,B.strand)) = y (circleOf t (B.second,B.strand)) := by
  let detects : Circle s → Prop := Quot.lift B.inside
    (fun _ _ h => propext (B.inside_join hs₀ hs₁ h))
  apply hsad.1
  intro q hq he
  have hi : B.inside q := Eq.mp (congrArg detects he) (show B.inside (B.second,B.strand) from ⟨rfl,B.hit⟩)
  rcases hq.1 with hj | hj
  · exact hj₁ (hj.symm.trans hi.1)
  · exact hj₀ ((step_injective _) (((Fin.ext hj).symm.trans hi.1).trans B.consecutive.symm))

/-- Open one side of the digon to the vertical smoothing. The side may be the first
or second crossing. All exterior resolutions are arbitrary. -/
structure Opening (s t : Resolution d) where
  side : Crossing d
  outer : Crossing d
  which : (side = B.first ∧ outer = B.first) ∨ (side = B.second ∧ outer = step B.second)
  closed_first : s B.first ≠ oriented d B.first
  closed_second : s B.second ≠ oriented d B.second
  open_side : t side = oriented d side
  away : ∀ j ≠ side, s j = t j

namespace Opening

variable {B} {s t : Resolution d} (O : B.Opening s t)

theorem ends : (O.side = O.outer ∧ step O.side = B.second) ∨
    (O.side = B.second ∧ step O.side = O.outer) := by
  rcases O.which with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁.trans h₂.symm, h₁ ▸ B.consecutive⟩
  exact Or.inr ⟨h₁, h₁ ▸ h₂.symm⟩

theorem outer_ne : O.outer ≠ B.second :=
  O.which.elim (fun h => h.2 ▸ B.distinct) (fun h => h.2 ▸ B.next_ne)

theorem side_hit (k : Fin d.strands) : atCrossing O.side k ↔ atCrossing B.first k := by
  rcases O.which with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h]
  exact B.second_iff _

theorem closed : s O.side ≠ oriented d O.side :=
  O.which.elim (fun h => h.1 ▸ O.closed_first) (fun h => h.1 ▸ O.closed_second)

theorem slide (k : Fin d.strands) : circleOf t (B.second,k) = circleOf t (O.outer,k) := by
  have h : circleOf t (O.side,k) = circleOf t (step O.side,k) :=
    Quot.sound ⟨O.side, Or.inl ⟨rfl,rfl,rfl,Or.inl O.open_side⟩⟩
  rcases O.ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₂,h₁] at h
  · exact h.symm
  exact h

include O in
theorem inner_closed {i k : Fin d.strands} (hi : atCrossing B.first i) (hk : atCrossing B.first k) :
    circleOf s (B.second,i) = circleOf s (B.second,k) :=
  horizontal_eq O.closed_first (Or.inr B.consecutive.symm) hi hk

theorem outer_closed {i k : Fin d.strands} (hi : atCrossing B.first i) (hk : atCrossing B.first k) :
    circleOf s (O.outer,i) = circleOf s (O.outer,k) :=
  horizontal_eq O.closed (O.ends.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.symm))
    ((O.side_hit _).mpr hi) ((O.side_hit _).mpr hk)

include O in
theorem inner_open {i k : Fin d.strands} (hi : atCrossing B.first i) (hk : atCrossing B.first k) :
    circleOf t (B.second,i) = circleOf t (B.second,k) := by
  rcases O.which with ⟨h,_⟩ | ⟨h,_⟩
  · have he := O.away B.second (h ▸ B.distinct.symm)
    exact horizontal_eq (he ▸ O.closed_second) (Or.inl rfl)
      ((B.second_iff _).mpr hi) ((B.second_iff _).mpr hk)
  · have he := O.away B.first (h ▸ B.distinct)
    exact horizontal_eq (he ▸ O.closed_first) (Or.inr B.consecutive.symm) hi hk

theorem outer_open {i k : Fin d.strands} (hi : atCrossing B.first i) (hk : atCrossing B.first k) :
    circleOf t (O.outer,i) = circleOf t (O.outer,k) :=
  (O.slide _).symm.trans ((O.inner_open hi hk).trans (O.slide _))

open scoped Classical
noncomputable section

private def project (p : Node d) : Option (Circle t) :=
  if B.inside p then none else some (circleOf t p)

include O in
private theorem project_join {p q : Node d} (h : joined s p q) :
    project (B := B) (t := t) p = project (B := B) q := by
  have hi := B.inside_join O.closed_first O.closed_second h
  by_cases hp : B.inside p
  · simp [project,hp,hi.mp hp]
  simp only [project, ite_eq_right hp, ite_eq_right (hi.not.mp hp), Option.some.injEq]
  obtain ⟨j,hj⟩ := h
  by_cases he : j = O.side
  · subst j
    rcases hj with ⟨h₁,h₂,hk,hv⟩ | ⟨_, h₁,h₂,hl⟩
    · exact Quot.sound ⟨_, Or.inl ⟨h₁,h₂,hk,Or.inl O.open_side⟩⟩
    have hitp := (O.side_hit _).mp (Or.inl h₁)
    have hitq := (O.side_hit _).mp (Or.inr h₂)
    have level : p.1 = q.1 ∧ (p.1 = B.second ∨ p.1 = O.outer) := by
      rcases hl with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨ha.trans hb.symm, O.ends.elim (fun h => Or.inr (ha.trans h.1))
          (fun h => Or.inl (ha.trans h.1))⟩
      · have h' : p.1 = step O.side := Fin.ext ha
        exact ⟨Fin.ext (ha.trans hb.symm), O.ends.elim (fun h => Or.inl (h'.trans h.2))
          (fun h => Or.inr (h'.trans h.2))⟩
    have hpo := level.2.resolve_left (fun hl => hp ⟨hl,hitp⟩)
    have hq := level.1.symm.trans hpo
    change circleOf t (p.1,p.2) = circleOf t (q.1,q.2)
    rw [hpo,hq]
    exact O.outer_open hitp hitq
  exact Quot.sound ⟨j, O.away _ he ▸ hj⟩

private def insertNode (p : Node d) : Circle s :=
  if B.inside p then circleOf s (O.outer,p.2) else circleOf s p

private theorem insert_join {p q : Node d} (h : joined t p q) :
    O.insertNode p = O.insertNode q := by
  obtain ⟨j,hj⟩ := h
  by_cases he : j = O.side
  · subst j
    rcases hj with ⟨h₁,h₂,hk,_⟩ | ⟨hn, _⟩
    · have h₂' : q.1 = step O.side := Fin.ext h₂
      obtain ⟨a,k⟩ := p
      obtain ⟨b,l⟩ := q
      change a = O.side at h₁
      change b = step O.side at h₂'
      change k = l at hk
      subst a b l
      by_cases hk : atCrossing B.first k
      · rcases O.ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
          rw [h₂, h₁] <;> simp only [insertNode, inside, O.outer_ne, false_and, true_and,
            hk, ite_true, ite_false]
      · simp only [insertNode, inside, hk, and_false, ite_false]
        exact Quot.sound ⟨O.side, Or.inl ⟨rfl,rfl,rfl,Or.inr ((O.side_hit k).not.mpr hk)⟩⟩
    exact (hn O.open_side).elim
  have hs : joined s p q := ⟨j, (O.away _ he).symm ▸ hj⟩
  have hi := B.inside_join O.closed_first O.closed_second hs
  by_cases hp : B.inside p
  · have hq := hi.mp hp
    simp only [insertNode, ite_eq_left hp, ite_eq_left hq]
    exact O.outer_closed hp.2 hq.2
  simp only [insertNode, ite_eq_right hp, ite_eq_right (hi.not.mp hp)]
  exact Quot.sound hs

/-- With both crossings horizontal the circles are those of the opened diagram
together with the isolated circle on the middle level. -/
def circles : Circle s ≃ Option (Circle t) where
  toFun := Quot.lift (project (B := B)) (fun _ _ => O.project_join)
  invFun x := x.elim (circleOf s (B.second,B.strand)) (Quot.lift O.insertNode (fun _ _ => O.insert_join))
  left_inv := by
    intro c
    induction c using Quot.ind with
    | _ p =>
      by_cases hp : B.inside p
      · simp only [project, ite_eq_left hp, Option.elim_none]
        obtain ⟨j,k⟩ := p
        obtain ⟨rfl,hk⟩ := hp
        exact O.inner_closed B.hit hk
      · simp only [project, ite_eq_right hp, Option.elim_some]
        change O.insertNode p = circleOf s p
        simp [insertNode,hp]
  right_inv := by
    rintro (_ | c)
    · change project (B := B) (t := t) (B.second,B.strand) = none
      simp [project, inside, B.hit]
    · induction c using Quot.ind with
      | _ p =>
        simp only [Option.elim_some, insertNode]
        split_ifs with hp
        · have ho : ¬ B.inside (O.outer,p.2) := fun h => O.outer_ne h.1
          change project (B := B) (t := t) _ = some _
          rw [project, ite_eq_right ho]
          obtain ⟨j,k⟩ := p
          obtain ⟨rfl,_⟩ := hp
          exact congrArg some (O.slide k).symm
        · change project (B := B) (t := t) p = some _
          simp [project,hp,circleOf]

theorem circles_inside {p : Node d} (hp : B.inside p) : O.circles (circleOf s p) = none := by
  change project p = none
  simp [project,hp]

theorem circles_outside {p : Node d} (hp : ¬ B.inside p) :
    O.circles (circleOf s p) = some (circleOf t p) := by
  change project p = some _
  simp [project,hp]

end
end Opening
end Digon
end Submission.Lib.LeeDigon
