import Submission.Lib.LeeMovieRank
import Submission.Lib.LeeSaddles.LocalForm

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue)
open scoped Classical

variable {d : Diagram}

noncomputable section

/-- Multiplication by X on one circle interchanges its two labels. -/
def flipLabel {A : Type*} (c : A) (l : A → Bool) (k : A) : Bool :=
  if k = c then !(l k) else l k

theorem flipLabel_twice {A : Type*} (c : A) (l : A → Bool) :
    flipLabel c (flipLabel c l) = l := by
  funext k
  by_cases h : k = c <;> simp [flipLabel, h]

/-- The dot at a marked arc acts in every resolution on the circle containing that arc. -/
def dot (p : Node d) (a : Enhancement d) : Enhancement d :=
  ⟨a.1, flipLabel (circleOf a.1 p) a.2⟩

theorem dot_twice (p : Node d) (a : Enhancement d) : dot p (dot p a) = a := by
  rcases a with ⟨s, l⟩
  simp [dot, flipLabel_twice]

def dotEquiv (p : Node d) : Enhancement d ≃ Enhancement d :=
  Function.Involutive.toPerm _ (dot_twice p)

private theorem count_flip_false {A : Type*} [Finite A] (c : A) (l : A → Bool)
    (h : l c = false) : countTrue (flipLabel c l) = countTrue l + 1 := by
  classical
  let _ := Fintype.ofFinite A
  have hs : Finset.univ.filter (fun i : A => flipLabel c l i = true) =
      insert c (Finset.univ.filter (fun i : A => l i = true)) := by
    ext i
    by_cases he : i = c <;> simp [flipLabel, he, h]
  simp only [countTrue, Nat.card_eq_fintype_card, Fintype.card_subtype, hs]
  rw [Finset.card_insert_of_notMem]
  simp [h]

theorem xCount_dot (p : Node d) (a : Enhancement d) :
    xCount (dot p a) = xCount a + 1 ∨ xCount a = xCount (dot p a) + 1 := by
  let c := circleOf a.1 p
  change countTrue (flipLabel c a.2) = countTrue a.2 + 1 ∨
    countTrue a.2 = countTrue (flipLabel c a.2) + 1
  cases h : a.2 c with
  | false => exact Or.inl (count_flip_false c a.2 h)
  | true =>
    right
    have hf : flipLabel c a.2 c = false := by simp [flipLabel, h]
    simpa only [flipLabel_twice] using (count_flip_false c (flipLabel c a.2) hf)

theorem quantumDegree_dot (p : Node d) (a : Enhancement d) :
    quantumDegree (dot p a) = quantumDegree a - 2 ∨
      quantumDegree (dot p a) = quantumDegree a + 2 := by
  rcases xCount_dot p a with h | h <;>
    simp only [quantumDegree, show (dot p a).1 = a.1 from rfl] <;> omega

/- The following four off-crossing lemmas extend the knot-only quotient argument in
Submission.Lib.LeeSaddles.Saddle to the intermediate link diagrams of a movie. -/
private abbrev AgreeOff (j : Crossing d) (s t : Resolution d) := ∀ k ≠ j, s k = t k

private def Meets (j : Crossing d) (s : Resolution d) (c : Circle s) : Prop :=
  ∃ p : Node d, incident j p ∧ circleOf s p = c

/-- An edge altered at one crossing has both endpoints in the crossing. -/
private theorem joined_or_incident {j : Crossing d} {s t : Resolution d} (h : AgreeOff j s t)
    {p q : Node d} (hpq : joined s p q) : joined t p q ∨ incident j p ∧ incident j q := by
  obtain ⟨k, hk⟩ := hpq
  by_cases he : k = j
  · subst k
    rcases hk with ⟨hp, hq, hs, hv⟩ | ⟨_, hp, hq, hl⟩
    · by_cases ha : atCrossing j p.2
      · exact Or.inr ⟨⟨Or.inl hp, ha⟩, ⟨Or.inr hq, hs ▸ ha⟩⟩
      · exact Or.inl ⟨j, Or.inl ⟨hp, hq, hs, Or.inr ha⟩⟩
    · right
      rcases hl with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
      · exact ⟨⟨Or.inl hp', Or.inl hp⟩, ⟨Or.inl hq', Or.inr hq⟩⟩
      · exact ⟨⟨Or.inr hp', Or.inl hp⟩, ⟨Or.inr hq', Or.inr hq⟩⟩
  · exact Or.inl ⟨k, (h k he) ▸ hk⟩

/-- Collapse every circle meeting the crossing to a single marker.
The resulting labels are well-defined in either resolution. -/
private noncomputable def offLabel {j : Crossing d} {s t : Resolution d} (h : AgreeOff j t s) :
    Circle t → Option (Circle s) := by
  classical
  let f : Node d → Option (Circle s) := fun p =>
    if Meets j s (circleOf s p) then none else some (circleOf s p)
  refine Quot.lift f ?_
  intro p q hpq
  rcases joined_or_incident h hpq with heq | ⟨hp, hq⟩
  · have h' : circleOf s p = circleOf s q := Quot.sound heq
    simp only [f, h']
  · have hp' : Meets j s (circleOf s p) := ⟨p, hp, rfl⟩
    have hq' : Meets j s (circleOf s q) := ⟨q, hq, rfl⟩
    simp [f, hp', hq']

private theorem circle_eq_of_off {j : Crossing d} {s t : Resolution d} (h : AgreeOff j t s)
    {p q : Node d} (hp : ¬ Meets j s (circleOf s p))
    (heq : circleOf t p = circleOf t q) : circleOf s p = circleOf s q := by
  classical
  have hx := congrArg (offLabel h) heq
  change (if Meets j s (circleOf s p) then none else some (circleOf s p)) =
    (if Meets j s (circleOf s q) then none else some (circleOf s q)) at hx
  by_cases hq : Meets j s (circleOf s q)
  · simp [hp, hq] at hx
  · simpa [hp, hq] using hx

private theorem meets_iff {j : Crossing d} {s t : Resolution d} (h : AgreeOff j s t) (p : Node d) :
    Meets j s (circleOf s p) ↔ Meets j t (circleOf t p) := by
  suffices aux : ∀ {s t : Resolution d}, AgreeOff j s t → ¬ Meets j s (circleOf s p) →
      ¬ Meets j t (circleOf t p) by
    classical
    exact not_iff_not.mp ⟨aux h, aux (fun k hk => (h k hk).symm)⟩
  intro s t h hp ⟨q, hq, heq⟩
  exact hp ⟨q, hq, (circle_eq_of_off (fun k hk => (h k hk).symm) hp heq.symm).symm⟩

/-- The two marks agree on all unaffected circles when they mark the same arc,
or when they mark arbitrary incident arcs at the saddle. -/
private theorem mark_compat {j : Crossing d} {s t : Resolution d} (h : AgreeOff j s t)
    {p q : Node d} (hpq : p = q ∨ incident j p ∧ incident j q)
    (u : Node d) (hu : ¬ Meets j s (circleOf s u)) :
    circleOf s u = circleOf s p ↔ circleOf t u = circleOf t q := by
  have hut := (meets_iff h u).not.mp hu
  rcases hpq with rfl | ⟨hp, hq⟩
  · exact ⟨circle_eq_of_off h hut, circle_eq_of_off (fun k hk => (h k hk).symm) hu⟩
  · exact ⟨fun he => (hu ⟨p, hp, he.symm⟩).elim, fun he => (hut ⟨q, hq, he.symm⟩).elim⟩

private theorem saddle_dot_of_saddle {j : Crossing d} {a z : Enhancement d}
    (he : cubeEdge j a.1 z.1) {p q : Node d} (hpq : p = q ∨ incident j p ∧ incident j q)
    (hs : saddleLabels j a z) : saddleLabels j (dot p a) (dot q z) := by
  constructor
  · intro u hu
    have hout := hs.1 u hu
    have hsafe : ¬ Meets j a.1 (circleOf a.1 u) := fun ⟨v, hv, h⟩ => hu v hv h.symm
    have hc := mark_compat he.2.2 hpq u hsafe
    change flipLabel (circleOf a.1 p) a.2 (circleOf a.1 u) =
      flipLabel (circleOf z.1 q) z.2 (circleOf z.1 u)
    by_cases h : circleOf a.1 u = circleOf a.1 p
    · simp only [flipLabel, ite_eq_left h, ite_eq_left (hc.mp h), hout]
    · simp only [flipLabel, ite_eq_right h, ite_eq_right (hc.not.mp h), hout]
  · have ha := xCount_dot p a
    have hz := xCount_dot q z
    change (_ ∧ _ ∨ _ ∧ _)
    rcases hs.2 with ⟨hcard, hpar⟩ | ⟨hcard, hpar⟩
    · exact Or.inl ⟨hcard, by omega⟩
    · exact Or.inr ⟨hcard, by omega⟩

theorem saddle_dot_iff {j : Crossing d} {a z : Enhancement d} (he : cubeEdge j a.1 z.1)
    {p q : Node d} (hpq : p = q ∨ incident j p ∧ incident j q) :
    saddleLabels j (dot p a) z ↔ saddleLabels j a (dot q z) := by
  constructor
  · intro h
    simpa only [dot_twice] using
      (saddle_dot_of_saddle (a := dot p a) (z := z) he hpq h)
  · intro h
    simpa only [dot_twice] using
      (saddle_dot_of_saddle (a := a) (z := dot q z) he hpq h)

/-- Dots on a fixed arc commute with the signed rational Lee differential. -/
theorem coefficient_dot (p : Node d) (a z : Enhancement d) :
    coefficient (dot p a) z = coefficient a (dot p z) := by
  unfold coefficient
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : cubeEdge j a.1 z.1
  · simp only [show (dot p a).1 = a.1 from rfl, show (dot p z).1 = z.1 from rfl,
      he, true_and, saddle_dot_iff he (Or.inl (rfl : p = p))]
  · simp only [show (dot p a).1 = a.1 from rfl, show (dot p z).1 = z.1 from rfl,
      he, false_and, ite_false]

/-- When an edge crosses j, all dots incident to j have the same action across that edge. -/
theorem coefficient_dot_incident {j : Crossing d} {a z : Enhancement d}
    (hmove : a.1 j ≠ z.1 j) {p q : Node d} (hp : incident j p) (hq : incident j q) :
    coefficient (dot p a) z = coefficient a (dot q z) := by
  unfold coefficient
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : cubeEdge k a.1 z.1
  · have hk : k = j := by
      by_contra h
      exact hmove (he.2.2 j (Ne.symm h))
    subst k
    simp only [show (dot p a).1 = a.1 from rfl, show (dot q z).1 = z.1 from rfl,
      he, true_and, saddle_dot_iff he (Or.inr ⟨hp, hq⟩)]
  · simp only [show (dot p a).1 = a.1 from rfl, show (dot q z).1 = z.1 from rfl,
      he, false_and, ite_false]

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
