import Submission.Obl.Piccirillo__leeRankStabilization.Edges

namespace Submission.Obl.Piccirillo__leeRankStabilization
open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue)
noncomputable section
open scoped Classical

private theorem eq_or_toggle {A : Type*} (m : A) (a z : A → Bool) (h : ∀ c ≠ m, a c = z c) :
    z = a ∨ z = toggle m a := by
  by_cases he : z m = a m
  · left; funext c
    by_cases hc : c = m
    · rwa [hc]
    · exact (h c hc).symm
  · right; funext c
    by_cases hc : c = m
    · subst c
      cases h' : z m <;> cases h'' : a m <;> simp_all [toggle]
    · simp [toggle,hc,h c hc]

private theorem toggle_ne {A : Type*} (m : A) (a : A → Bool) : toggle m a ≠ a := by
  intro h; have hh := congrFun h m
  simp [toggle] at hh

namespace Curl
variable (C : Curl)

def act (b : Bool) (a : State C.d) := if b = C.neg then a else flip C.markNode a
def cross (a z : State C.d) (b : Bool) : ℚ := if z = C.act b a then (-1 : ℚ) ^ ones a.1 else 0

@[simp] theorem act_act (b : Bool) (a : State C.d) : C.act b (C.act b a) = a := by
  by_cases h : b = C.neg <;> simp [act,h]

@[simp] theorem act_res (b : Bool) (a : State C.d) : (C.act b a).1 = a.1 := by
  delta act; split <;> rfl

theorem cross_symm (a z : State C.d) (b : Bool) : C.cross a z b = C.cross z a b := by
  by_cases h : z = C.act b a
  · subst z; simp [cross]
  · have h' : a ≠ C.act b z := fun hh => h (by rw [hh,act_act])
    simp [cross,h,h']

private theorem tip_test (s : Resolution C.d) (a z : CutCircle s → Bool) (b : Bool) (srcV : Bool) :
    (let l := if srcV then some b else none
     let u := if srcV then none else some b
     saddleLabels C.tip (C.ext ⟨s,a⟩ l) (C.ext ⟨s,z⟩ u)) ↔
      z = (if b = !srcV then a else toggle (C.mark s) a) := by
  let l := if srcV then some b else none
  let u := if srcV then none else some b
  change (Agrees C.tip (C.ext ⟨s,a⟩ l) (C.ext ⟨s,z⟩ u) ∧
    parityTest (Nat.card (Circle (C.extRes s l.isSome))) (Nat.card (Circle (C.extRes s u.isSome)))
      (xCount (C.ext ⟨s,a⟩ l)) (xCount (C.ext ⟨s,z⟩ u))) ↔ _
  rw [C.agrees_tip,C.card_ext,C.card_ext,C.count_ext,C.count_ext]
  by_cases ho : ∀ c ≠ C.mark s, a c = z c
  · rw [and_iff_right ho]
    have ht := toggle_count (C.mark s) a
    have hn := toggle_ne (C.mark s) a
    rcases eq_or_toggle (C.mark s) a z ho with hz | hz
    all_goals subst z
    all_goals
      cases srcV <;> cases b <;> simp [l,u,parityTest,hn,Ne.symm hn]
    all_goals
      cases ha : a (C.mark s) <;> simp [ha] at ht <;> omega
  · apply iff_of_false (fun h => ho h.1)
    intro hh
    apply ho
    intro c hc
    rw [hh]
    split <;> simp [toggle,hc]

private def tipTerm (a z : State C.d) (l u : Option Bool) : ℚ :=
  if cubeEdge C.tip (C.ext a l).1 (C.ext z u).1 ∧ saddleLabels C.tip (C.ext a l) (C.ext z u)
    then sign C.tip (C.ext a l).1 else 0

theorem coefficient_parts (a z : State C.d) (l u : Option Bool) :
    coefficient (C.ext a l) (C.ext z u) = (if l = u then entry a z else 0) + C.tipTerm a z l u := by
  unfold coefficient
  rw [C.sum_cross]
  congr 1
  change (∑ j, if cubeEdge (C.old j) (C.ext a l).1 (C.ext z u).1 ∧ saddleLabels (C.old j) (C.ext a l) (C.ext z u) then sign (C.old j) (C.extRes a.1 l.isSome) else 0) = _
  simp only [old_block,prefix_old]
  by_cases h : l = u <;> simp [h,entry]

private theorem tip_same (a z : State C.d) (l u : Option Bool) (h : l.isSome = u.isSome) :
    C.tipTerm a z l u = 0 := by
  apply ite_eq_right
  rintro ⟨he,_⟩
  obtain ⟨⟨h₁,h₂⟩,_⟩ := (C.tip_edge ..).mp he
  rw [h,h₂] at h₁
  contradiction

private theorem tip_mixed (a z : State C.d) (b v : Bool) :
    C.tipTerm a z (if v then some b else none) (if v then none else some b) =
      if C.neg = !v then C.cross a z b else 0 := by
  let l := if v then some b else none
  let u := if v then none else some b
  change (if cubeEdge C.tip (C.extRes _ _) (C.extRes _ _) ∧ saddleLabels C.tip (C.ext a l) (C.ext z u)
    then sign C.tip (C.extRes _ _) else 0) = _
  rw [C.tip_edge,C.prefix_tip]
  have hv : (C.lastBit l.isSome = false ∧ C.lastBit u.isSome = true) ↔ C.neg = !v := by
    cases v <;> cases hn : C.neg <;> simp [l,u,lastBit,hn]
  rw [hv]
  by_cases hn : C.neg = !v
  · simp only [hn,ite_true,true_and]
    delta cross
    apply if_congr _ rfl rfl
    rcases a with ⟨s,a⟩
    rcases z with ⟨t,z⟩
    by_cases he : s = t
    · subst t
      change (s = s ∧ _) ↔ _
      rw [and_iff_right rfl,C.tip_test]
      by_cases hb : b = !v <;> simp [act,hn,hb,flip,mark,heq_eq_eq]
    · apply iff_of_false (fun h => he h.1)
      intro h; exact he ((congrArg Sigma.fst h).trans (C.act_res _ _)).symm
  · simp [hn]

@[simp] theorem coefficient_hh (a z : State C.d) :
    coefficient (C.ext a none) (C.ext z none) = entry a z := by
  rw [C.coefficient_parts,C.tip_same _ _ _ _ rfl]; simp

@[simp] theorem coefficient_vv (a z : State C.d) (b c : Bool) :
    coefficient (C.ext a (some b)) (C.ext z (some c)) = if b = c then entry a z else 0 := by
  rw [C.coefficient_parts,C.tip_same a z (some b) (some c) rfl]; simp

@[simp] theorem coefficient_vh (a z : State C.d) (b : Bool) :
    coefficient (C.ext a (some b)) (C.ext z none) = if C.neg = false then C.cross a z b else 0 := by
  rw [C.coefficient_parts]; simpa using C.tip_mixed a z b true

@[simp] theorem coefficient_hv (a z : State C.d) (b : Bool) :
    coefficient (C.ext a none) (C.ext z (some b)) = if C.neg = true then C.cross a z b else 0 := by
  rw [C.coefficient_parts]; simpa using C.tip_mixed a z b false

end Curl
end
end Submission.Obl.Piccirillo__leeRankStabilization
