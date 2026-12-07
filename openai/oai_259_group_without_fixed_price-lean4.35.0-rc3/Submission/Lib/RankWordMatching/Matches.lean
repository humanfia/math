/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.RowWords

/-! Coefficient-sensitive interval matches from Section 6. -/

namespace Submission.Lib.RankWordMatching

variable {V G : Type*} [Group G]

/-- Two intervals have the same exterior letters and the same values of
all intervening coefficient gaps. Both endpoints are exterior. -/
inductive GapMatch (A : Finset V) (x : V → G) : Word V → Word V → Prop
  | single (d : V × Bool) (hd : d.1 ∉ A) : GapMatch A x [d] [d]
  | extend (d : V × Bool) (hd : d.1 ∉ A) (a b u v : Word V)
      (ha : ∀ e ∈ a, e.1 ∈ A) (hb : ∀ e ∈ b, e.1 ∈ A)
      (hval : value x a = value x b) (rest : GapMatch A x u v) :
      GapMatch A x (d :: (a ++ u)) (d :: (b ++ v))

theorem exterior_eq_nil_of_coefficient [DecidableEq V] (A : Finset V) (w : Word V)
    (hw : ∀ d ∈ w, d.1 ∈ A) : exterior A w = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro d hd
  simp [hw d hd]

namespace GapMatch

theorem exterior_eq [DecidableEq V] {A : Finset V} {x : V → G} {u v : Word V}
    (h : GapMatch A x u v) : exterior A u = exterior A v := by
  induction h with
  | single => rfl
  | extend d hd a b u v ha hb hval rest ih =>
    simp only [exterior, List.filter_cons, decide_eq_true hd,
      if_true, List.filter_append] at *
    rw [show a.filter (fun e => decide (e.1 ∉ A)) = [] from
      exterior_eq_nil_of_coefficient A a ha,
      show b.filter (fun e => decide (e.1 ∉ A)) = [] from
        exterior_eq_nil_of_coefficient A b hb]
    simpa using ih

theorem value_eq {A : Finset V} {x : V → G} {u v : Word V}
    (h : GapMatch A x u v) : value x u = value x v := by
  induction h with
  | single => rfl
  | extend d hd a b u v ha hb hval rest ih => simp [hval, ih]

theorem head_exterior {A : Finset V} {x : V → G} {u v : Word V}
    (h : GapMatch A x u v) : ∀ d, u.head? = some d → d.1 ∉ A := by
  cases h with
  | single e he => simpa using he
  | extend e he a b u v ha hb hval rest => simpa using he

theorem nonempty {A : Finset V} {x : V → G} {u v : Word V}
    (h : GapMatch A x u v) : u ≠ [] := by
  cases h <;> simp

theorem last_exterior {A : Finset V} {x : V → G} {u v : Word V}
    (h : GapMatch A x u v) : ∀ d, u.getLast? = some d → d.1 ∉ A := by
  induction h with
  | single e he => simpa using he
  | extend e he a b u v ha hb hval rest ih =>
    have hau : a ++ u ≠ [] := List.append_ne_nil_of_right_ne_nil a rest.nonempty
    simpa only [List.getLast?_cons_of_ne_nil hau,
      List.getLast?_append_of_ne_nil a rest.nonempty] using ih

theorem exterior_pos [DecidableEq V] {A : Finset V} {x : V → G} {u v : Word V}
    (h : GapMatch A x u v) : 0 < (exterior A u).length := by
  cases h with
  | single d hd => simp [exterior, hd]
  | extend d hd a b u v ha hb hval rest => simp [exterior, hd]

/-- A match can be cut immediately after any specified exterior
occurrence, retaining the original spelling on each side. -/
theorem take_exterior [DecidableEq V] {A : Finset V} {x : V → G} {u v : Word V}
    (h : GapMatch A x u v) (k : ℕ) (hk : 1 ≤ k)
    (hku : k ≤ (exterior A u).length) :
    ∃ u₁ u₂ v₁ v₂ : Word V,
      u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧ GapMatch A x u₁ v₁ ∧
        (exterior A u₁).length = k := by
  induction h generalizing k with
  | single d hd =>
    have he : k = 1 := by
      simp [exterior, hd] at hku
      omega
    subst k
    exact ⟨[d], [], [d], [], by simp, by simp, .single d hd, by simp [exterior, hd]⟩
  | extend d hd a b u v ha hb hval rest ih =>
    by_cases hk1 : k = 1
    · subst k
      exact ⟨[d], a ++ u, [d], b ++ v, rfl, rfl, .single d hd,
        by simp [exterior, hd]⟩
    · have hea := exterior_eq_nil_of_coefficient A a ha
      have hkrest : k - 1 ≤ (exterior A u).length := by
        have he : (exterior A (d :: (a ++ u))).length =
            1 + (exterior A u).length := by
          simp only [exterior_cons_of_not_mem A d _ hd, exterior_append, hea,
            List.nil_append, List.length_cons]
          omega
        rw [he] at hku
        omega
      obtain ⟨u₁, u₂, v₁, v₂, hu, hv, hm, he⟩ := ih (k - 1) (by omega) hkrest
      refine ⟨d :: (a ++ u₁), u₂, d :: (b ++ v₁), v₂, ?_, ?_,
        .extend d hd a b u₁ v₁ ha hb hval hm, ?_⟩
      · simp [hu, List.append_assoc]
      · simp [hv, List.append_assoc]
      · simp only [exterior_cons_of_not_mem A d _ hd, exterior_append, hea,
          List.nil_append, List.length_cons]
        omega

end GapMatch

end Submission.Lib.RankWordMatching
