import Submission.Obl.Piccirillo__leeRankCancelFront.LinkComplex
import Submission.Obl.Piccirillo__leeRankCancelFront.Lift
import Submission.Lib.LeeDigon

namespace Submission.Obl.Piccirillo__leeRankCancelFront

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section
attribute [local instance] smoothCircleFintype

open Submission.Lib.LeeDigon

variable {d : Diagram} {dual : Bool}

/-- The surviving resolution is vertical at both crossings. -/
def Vertical (B : Digon d) (a : Enhancement d) : Prop :=
  a.1 B.first = oriented d B.first ∧ a.1 B.second = oriented d B.second

/-- Name the two crossings in the order used by the elimination. Opening side
takes the double-horizontal state to the terminal face of the chosen complex. -/
structure Sides (B : Digon d) (dual : Bool) where
  side : Crossing d
  other : Crossing d
  order : (side = B.first ∧ other = B.second) ∨ (side = B.second ∧ other = B.first)
  side_oriented : oriented d side = !dual
  other_oriented : oriented d other = dual

namespace Sides

variable {B : Digon d} (Q : Sides B dual)

def of_opposite (B : Digon d) (dual : Bool) (opp : oriented d B.second = !oriented d B.first) :
    Sides B dual := by
  by_cases h : oriented d B.first = dual
  · exact ⟨B.second, B.first, Or.inr ⟨rfl,rfl⟩, by rw [opp,h], h⟩
  · have e : oriented d B.first = !dual := by cases dual <;> simpa using h
    exact ⟨B.first, B.second, Or.inl ⟨rfl,rfl⟩, e, by rw [opp,e,Bool.not_not]⟩

theorem ne : Q.side ≠ Q.other :=
  Q.order.elim (fun h => h.1 ▸ h.2 ▸ B.distinct) (fun h => h.1 ▸ h.2 ▸ B.distinct.symm)

theorem vertical_iff (a : Enhancement d) :
    Vertical B a ↔ a.1 Q.side = !dual ∧ a.1 Q.other = dual := by
  trans a.1 Q.side = oriented d Q.side ∧ a.1 Q.other = oriented d Q.other
  · rcases Q.order with ⟨hs,ho⟩ | ⟨hs,ho⟩ <;> rw [hs,ho]
    · rfl
    · exact and_comm
  rw [Q.side_oriented, Q.other_oriented]

def Terminal (s : Resolution d) : Prop := s Q.side = !dual ∧ s Q.other = !dual
def Closed (s : Resolution d) : Prop := s Q.side = dual ∧ s Q.other = !dual

theorem both_horizontal {s : Resolution d} (h : Q.Closed s) :
    s B.first ≠ oriented d B.first ∧ s B.second ≠ oriented d B.second := by
  have hs : s Q.side ≠ oriented d Q.side := by rw [h.1,Q.side_oriented]; cases dual <;> decide
  have ho : s Q.other ≠ oriented d Q.other := by rw [h.2,Q.other_oriented]; cases dual <;> decide
  rcases Q.order with ⟨hs',ho'⟩ | ⟨hs',ho'⟩ <;> rw [hs'] at hs <;> rw [ho'] at ho
  · exact ⟨hs,ho⟩
  · exact ⟨ho,hs⟩

def close (t : Resolution d) : Resolution d := Function.update t Q.side dual

theorem close_closed {t : Resolution d} (ht : Q.Terminal t) : Q.Closed (Q.close t) :=
  ⟨Function.update_self .., (Function.update_of_ne Q.ne.symm ..).trans ht.2⟩

theorem same_terminal {t u : Resolution d} (ht : Q.Terminal t) (hu : Q.Terminal u)
    (he : ∀ k ≠ Q.side, Q.close t k = u k) : t = u := by
  funext k
  by_cases hk : k = Q.side
  · exact hk ▸ ht.1.trans hu.1.symm
  · simpa [close, hk] using he k hk

/-- The actual opening that supplies the pivot over a terminal resolution. -/
def opening {t : Resolution d} (ht : Q.Terminal t) : B.Opening (Q.close t) t where
  side := Q.side
  outer := if Q.side = B.first then B.first else step B.second
  which := by
    rcases Q.order with ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right (h ▸ B.distinct.symm)⟩
  closed_first := (Q.both_horizontal (Q.close_closed ht)).1
  closed_second := (Q.both_horizontal (Q.close_closed ht)).2
  open_side := ht.1.trans Q.side_oriented.symm
  away k hk := Function.update_of_ne hk ..

abbrev End (Q : Sides B dual) := {a : Enhancement d // Q.Terminal a.1}

def place (b : Q.End) : Enhancement d :=
  ⟨Q.close b.val.1, (Q.opening b.property).extend dual b.val.2⟩

theorem place_fst (b : Q.End) : (Q.place b).1 = Q.close b.val.1 := rfl

def loopLabel (B : Digon d) (a : Enhancement d) : Bool :=
  a.2 (circleOf a.1 (B.second,B.strand))

theorem loop_extend {t : Resolution d} (ht : Q.Terminal t) (q : Bool) (x : Circle t → Bool) :
    loopLabel B ⟨Q.close t,(Q.opening ht).extend q x⟩ = q := by
  have hi : B.inside (B.second,B.strand) := ⟨rfl,B.hit⟩
  simp only [loopLabel, Digon.Opening.extend, (Q.opening ht).circles_inside hi, Option.elim_none]

theorem place_injective : Function.Injective Q.place := by
  rintro ⟨⟨s,x⟩,hs⟩ ⟨⟨t,y⟩,ht⟩ he
  have hf := congrArg Sigma.fst he
  have hr : s = t := Q.same_terminal hs ht (fun k hk =>
    (congrFun hf k).trans (Function.update_of_ne hk ..))
  subst t
  change Sigma.mk (Q.close s) _ = Sigma.mk (Q.close s) _ at he
  have hlabels := (Sigma.mk.inj_iff.mp he).2
  have heq : (Q.opening hs).labelEquiv (dual,x) = (Q.opening hs).labelEquiv (dual,y) :=
    eq_of_heq hlabels
  exact congrArg (fun l => (⟨⟨s,l⟩,hs⟩ : Q.End)) (congrArg Prod.snd ((Q.opening hs).labelEquiv.injective heq))

theorem range_place (a : Enhancement d) :
    (∃ b, Q.place b = a) ↔ Q.Closed a.1 ∧ loopLabel B a = dual := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨Q.close_closed b.property, Q.loop_extend ..⟩
  · rintro ⟨hs,hl⟩
    obtain ⟨s,x⟩ := a
    have H : ∃ t, Q.Terminal t ∧ Q.close t = s := by
      refine ⟨Function.update s Q.side (!dual), ⟨Function.update_self ..,
        (Function.update_of_ne Q.ne.symm ..).trans hs.2⟩, ?_⟩
      funext k
      by_cases hk : k = Q.side
      · subst k
        exact (Function.update_self ..).trans hs.1.symm
      · simp [close,hk]
    obtain ⟨t,ht,rfl⟩ := H
    obtain ⟨⟨q,y⟩,rfl⟩ := (Q.opening ht).labelEquiv.surjective x
    have eq : q = dual := (Q.loop_extend ht q y).symm.trans hl
    subst q
    exact ⟨⟨⟨t,y⟩,ht⟩,rfl⟩

def weight (b : Q.End) : ℚ :=
  (-1 : ℚ) ^ Nat.card {k // k < Q.side ∧ (if dual then b.val.1 else Q.close b.val.1) k = true}

theorem weight_sq (b : Q.End) : Q.weight b * Q.weight b = 1 := by
  unfold weight
  rw [← mul_pow]
  norm_num

private theorem flow_pivot_same {t : Resolution d} (ht : Q.Terminal t) (x y : Circle t → Bool) :
    flow d dual ⟨t,y⟩ (Q.place ⟨⟨t,x⟩,ht⟩) =
      if x = y then Q.weight ⟨⟨t,x⟩,ht⟩ else 0 := by
  cases dual with
  | false =>
    have H := (Q.opening ht).coefficient_unit ⟨Function.update_self ..,ht.1,fun k hk => Function.update_of_ne hk ..⟩ x y
    by_cases he : x = y <;> simp only [he, ite_true, ite_false] at H ⊢ <;> exact H
  | true =>
    have H := (Q.opening ht).coefficient_counit ⟨ht.1,Function.update_self ..,fun k hk => (Function.update_of_ne hk ..).symm⟩ x y
    by_cases he : x = y <;> simp only [he, ite_true, ite_false] at H ⊢ <;> exact H

theorem pivot_entry (b c : Q.End) : flow d dual b.val (Q.place c) * Q.weight c =
    if b = c then 1 else 0 := by
  rcases b with ⟨⟨s,y⟩,hs⟩
  rcases c with ⟨⟨t,x⟩,ht⟩
  by_cases hst : t = s
  · subst t
    rw [Q.flow_pivot_same]
    by_cases hx : x = y
    · subst x
      rw [ite_eq_left rfl, ite_eq_left rfl, Q.weight_sq]
    · have hn : (⟨⟨s,y⟩,hs⟩ : Q.End) ≠ ⟨⟨s,x⟩,ht⟩ := by simpa [eq_comm] using hx
      rw [ite_eq_right hx,ite_eq_right hn,zero_mul]
  · have hzero : flow d dual ⟨s,y⟩ (Q.place ⟨⟨t,x⟩,ht⟩) = 0 := by
      by_contra hn
      obtain ⟨j,_,_,he,_⟩ := flow_edge hn
      have hj : Q.side = j := by
        by_contra h
        have e := he Q.side h
        have hsrc := (Q.close_closed ht).1
        exact (Bool.not_eq_self _).mp (hs.1.symm.trans (e.symm.trans hsrc))
      exact hst (Q.same_terminal ht hs (hj ▸ he))
    have hne : (⟨⟨s,y⟩,hs⟩ : Q.End) ≠ ⟨⟨t,x⟩,ht⟩ := fun e => hst (congrArg (Sigma.fst ∘ Subtype.val) e.symm)
    rw [hzero,zero_mul,ite_eq_right hne]

private theorem forbidden (b : Bool) : (!b) ≠ b := (Bool.not_eq_self b).mp

private theorem from_vertical {z a : Enhancement d} (ha : Vertical B a)
    (h : flow d dual z a ≠ 0) : Vertical B z ∨ Q.Terminal z.1 := by
  obtain ⟨s,o⟩ := (Q.vertical_iff _).mp ha
  obtain ⟨j,hsrc,htgt,he,_⟩ := flow_edge h
  have hs : Q.side ≠ j := fun e => forbidden dual (s.symm.trans (e ▸ hsrc))
  have hz := (he Q.side hs).symm.trans s
  by_cases hj : Q.other = j
  · exact Or.inr ⟨hz,hj ▸ htgt⟩
  · exact Or.inl ((Q.vertical_iff _).mpr ⟨hz,(he _ hj).symm.trans o⟩)

private theorem from_closed {z a : Enhancement d} (ha : Q.Closed a.1)
    (hla : loopLabel B a = dual) (h : flow d dual z a ≠ 0) :
    (∃ b, Q.place b = z) ∨ Q.Terminal z.1 := by
  obtain ⟨j,hsrc,htgt,he,hsad⟩ := flow_edge h
  have ho : Q.other ≠ j := fun e => forbidden dual (ha.2.symm.trans (e ▸ hsrc))
  have hz := (he Q.other ho).symm.trans ha.2
  by_cases hj : Q.side = j
  · exact Or.inr ⟨hj ▸ htgt,hz⟩
  · have hc : Q.Closed z.1 := ⟨(he _ hj).symm.trans ha.1,hz⟩
    have exterior : j ≠ B.first ∧ j ≠ B.second := by
      rcases Q.order with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> rw [hs] at hj <;> rw [ht] at ho
      · exact ⟨Ne.symm hj,Ne.symm ho⟩
      · exact ⟨Ne.symm ho,Ne.symm hj⟩
    apply Or.inl ((Q.range_place z).mpr ⟨hc,?_⟩)
    apply Eq.trans _ hla
    cases dual
    · obtain ⟨h₀,h₁⟩ := Q.both_horizontal ha
      exact (B.exterior_label h₀ h₁ a.2 z.2 exterior.1 exterior.2 hsad).symm
    · obtain ⟨h₀,h₁⟩ := Q.both_horizontal hc
      exact B.exterior_label h₀ h₁ z.2 a.2 exterior.1 exterior.2 hsad

/-- The pivot of the chosen (ordinary or dual) differential, including its
support constraints with every exterior differential present. -/
def toPivot : Pivot (flow d dual) (Vertical B) (fun a => Q.Terminal a.1) where
  place := ⟨Q.place,Q.place_injective⟩
  weight := Q.weight
  sq := Q.weight_sq
  separate b h := forbidden dual (b.property.2.symm.trans ((Q.vertical_iff _).mp h).2)
  place_not_v b h := forbidden dual (((Q.vertical_iff _).mp h).1.symm.trans (Q.close_closed b.property).1)
  place_not_b b h := forbidden dual (h.1.symm.trans (Q.close_closed b.property).1)
  from_v _ v := Q.from_vertical v.property
  from_place _ b := Q.from_closed (Q.close_closed b.property) (Q.loop_extend ..)
  pivot b c := by
    have h := Q.pivot_entry b c
    by_cases he : b = c <;> simp only [he, ite_true, ite_false] at h ⊢ <;> exact h

theorem flow_pivot_ne (b : Q.End) : flow d dual b.val (Q.place b) ≠ 0 := by
  intro hz
  simpa [hz] using Q.pivot_entry b b

theorem quantum_place (L : CubeLaws d) (b : Q.End) : quantumDegree (Q.place b) = quantumDegree b.val := by
  have hh := (flow_degree L (Q.flow_pivot_ne b)).1
  change (ones b.val.1 : ℤ) - _ = ((ones (Q.close b.val.1) : ℤ) - _) + _ at hh
  have hq := (Q.opening b.property).quantum_extend dual b.val.2
  change quantumDegree (Q.place b) = quantumDegree b.val + 1 - 2 * dual.toNat +
    ones (Q.close b.val.1) - ones b.val.1 at hq
  rw [hq]
  cases dual <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_zero, Nat.cast_one, ite_true, ite_false, Bool.false_eq_true] at hh ⊢ <;> omega

end Sides

end
end Submission.Obl.Piccirillo__leeRankCancelFront
