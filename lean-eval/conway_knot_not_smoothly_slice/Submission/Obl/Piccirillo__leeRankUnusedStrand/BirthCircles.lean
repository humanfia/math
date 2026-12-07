import Submission.Lib.LeeMovieRank

namespace Submission.Obl.Piccirillo__leeRankUnusedStrand.Birth

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

open scoped Classical
noncomputable section

/-- Add an unused strand to the right of a braid word. -/
abbrev addCircle (d : Diagram) : Diagram := ⟨d.strands + 1, d.word⟩

variable {d : Diagram}

def includeNode (p : Node d) : Node (addCircle d) := (p.1, p.2.castSucc)
def lastNode (j : Crossing d) : Node (addCircle d) := (j, Fin.last _)

private theorem last_far (hd : d.Valid) (j : Crossing d) : ¬ atCrossing (d := addCircle d) j (Fin.last _) := by
  have hg := (hd.2 d.word[j] (List.getElem_mem j.isLt)).2
  change ¬ (d.strands + 1 = d.word[j].natAbs ∨ d.strands = d.word[j].natAbs)
  omega

@[simp] theorem joins_included (s : Resolution d) (p q : Node d) :
    joined (d := addCircle d) s (includeNode p) (includeNode q) ↔ joined s p q := by
  delta joined
  apply exists_congr
  intro j
  simp only [includeNode, Fin.castSucc_inj]
  rfl

private theorem last_ne_included (hd : d.Valid) (s : Resolution d) (j : Crossing d) (q : Node d) :
    ¬ joined (d := addCircle d) s (lastNode j) (includeNode q) := by
  rintro ⟨k, hk⟩
  have hg := (hd.2 d.word[k] (List.getElem_mem k.isLt)).2
  rcases hk with ⟨_, _, h, _⟩ | ⟨_, h, _, _⟩
  · have h' : d.strands = q.2.val := congrArg Fin.val h
    omega
  · change d.strands + 1 = d.word[k].natAbs at h
    omega

private theorem included_ne_last (hd : d.Valid) (s : Resolution d) (p : Node d) (j : Crossing d) :
    ¬ joined (d := addCircle d) s (includeNode p) (lastNode j) := by
  rintro ⟨k, hk⟩
  have hg := (hd.2 d.word[k] (List.getElem_mem k.isLt)).2
  rcases hk with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · have h' : p.2.val = d.strands := congrArg Fin.val h
    omega
  · change d.strands = d.word[k].natAbs at h
    omega

private def projectNode (s : Resolution d) (p : Node (addCircle d)) : Option (Circle s) :=
  Fin.lastCases none (fun k => some (circleOf s (p.1, k))) p.2

private theorem project_join (hd : d.Valid) (s : Resolution d) (p q : Node (addCircle d))
    (h : joined (d := addCircle d) s p q) : projectNode s p = projectNode s q := by
  rcases p with ⟨i,p⟩
  rcases q with ⟨j,q⟩
  induction p using Fin.lastCases <;> induction q using Fin.lastCases
  · simp [projectNode]
  · rename_i v
    exact False.elim (last_ne_included hd s i (j,v) h)
  · rename_i u
    exact False.elim (included_ne_last hd s (i,u) j h)
  · rename_i u v
    simp only [projectNode, Fin.lastCases_castSucc, Option.some.injEq]
    exact Quot.sound ((joins_included s (i,u) (j,v)).mp h)

private def includeCircle (s : Resolution d) : Circle s → Circle (d := addCircle d) s :=
  Quot.map includeNode (fun p q => (joins_included s p q).mpr)

private theorem last_circle (hd : d.Valid) (s : Resolution d) (j : Crossing d) :
    circleOf (d := addCircle d) s (lastNode (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Crossing d)) =
      circleOf (d := addCircle d) s (lastNode j) := by
  rcases j with ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < d.word.length := by omega
    refine (ih hi').trans (Quot.sound ⟨⟨i,hi'⟩, Or.inl ⟨rfl, ?_, rfl, Or.inr (last_far hd _)⟩⟩)
    exact (Nat.mod_eq_of_lt hi).symm

/-- The new smoothing circles consist of the old circles and the new vertical circle. -/
def circles (hd : d.Valid) (j₀ : Crossing d) (s : Resolution d) :
    Circle (d := addCircle d) s ≃ Option (Circle s) where
  toFun := Quot.lift (projectNode s) (project_join hd s)
  invFun x := x.elim (circleOf (d := addCircle d) s (lastNode j₀)) (includeCircle s)
  left_inv := by
    intro c
    induction c using Quot.ind with
    | _ p =>
      rcases p with ⟨j,k⟩
      induction k using Fin.lastCases with
      | last =>
        change (projectNode s (lastNode j)).elim _ _ = _
        simp only [projectNode, lastNode, Fin.lastCases_last, Option.elim_none]
        exact (last_circle hd s j₀).symm.trans (last_circle hd s j)
      | cast k =>
        change (projectNode s (includeNode (j,k))).elim _ _ = _
        simp [projectNode, includeNode, includeCircle]
        rfl
  right_inv := by
    rintro (_ | c)
    · change projectNode s (lastNode j₀) = none
      simp [projectNode, lastNode]
    · induction c using Quot.ind with
      | _ p => change projectNode s (includeNode p) = _; simp [includeNode, projectNode]; rfl

@[simp] theorem circles_old (hd : d.Valid) (j₀ : Crossing d) (s : Resolution d) (p : Node d) :
    circles hd j₀ s (circleOf (d := addCircle d) s (includeNode p)) = some (circleOf s p) := by
  change projectNode s (includeNode p) = _
  simp [projectNode, includeNode]

@[simp] theorem circles_last (hd : d.Valid) (j₀ : Crossing d) (s : Resolution d) (j : Crossing d) :
    circles hd j₀ s (circleOf (d := addCircle d) s (lastNode j)) = none := by
  change projectNode s (lastNode j) = _
  simp [projectNode, lastNode]

variable (hd : d.Valid) (j₀ : Crossing d)

/-- An enhanced state gains one freely chosen tensor label. -/
abbrev extendEnhancement (a : Enhancement d) (l : Bool) : Enhancement (addCircle d) :=
  ⟨a.1, fun c => (circles hd j₀ a.1 c).elim l a.2⟩

def enhancements : Enhancement d × Bool ≃ Enhancement (addCircle d) where
  toFun x := extendEnhancement hd j₀ x.1 x.2
  invFun z := (⟨z.1, fun c => z.2 ((circles hd j₀ z.1).symm (some c))⟩,
    z.2 ((circles hd j₀ z.1).symm none))
  left_inv := by
    rintro ⟨⟨s,a⟩,l⟩
    let e := circles hd j₀ s
    have hl (u : Option (Circle s)) := congrArg (fun v : Option (Circle s) => v.elim l a)
      (e.apply_symm_apply u)
    apply Prod.ext
    · exact congrArg (Sigma.mk s) (funext (fun c => hl (some c)))
    · exact hl none
  right_inv := by
    rintro ⟨s,a⟩
    apply congrArg (Sigma.mk (β := fun t : Resolution (addCircle d) => Circle t → Bool) s)
    funext c
    let e := circles hd j₀ (d := d) s
    change (e c).elim (a (e.symm none)) (fun z => a (e.symm (some z))) = a c
    obtain ⟨v,rfl⟩ := e.symm.surjective c
    rw [e.apply_symm_apply]
    cases v <;> rfl

@[simp] theorem extend_label_old (a : Enhancement d) (l : Bool) (p : Node d) :
    (extendEnhancement hd j₀ a l).2 (circleOf (d := addCircle d) a.1 (includeNode p)) =
      a.2 (circleOf a.1 p) := by simp

@[simp] theorem extend_label_last (a : Enhancement d) (l : Bool) (j : Crossing d) :
    (extendEnhancement hd j₀ a l).2 (circleOf (d := addCircle d) a.1 (lastNode j)) = l := by
  simp

include hd j₀ in
theorem card_circles (s : Resolution d) :
    Nat.card (Circle (d := addCircle d) s) = Nat.card (Circle s) + 1 := by
  let _ : Fintype (Circle s) := Fintype.ofFinite _
  rw [Nat.card_congr (circles hd j₀ s)]
  simp [Nat.card_eq_fintype_card]

private theorem count_true_sum {C : Type*} [Fintype C] (a : C → Bool) :
    Nat.card {c : C // a c = true} = ∑ c : C, (a c).toNat := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro c _
  cases a c <;> rfl

theorem count_snoc {n : ℕ} (a : Fin n → Bool) (l : Bool) :
    Nat.card {i : Fin (n+1) // Fin.snoc (α := fun _ => Bool) a l i = true} =
      Nat.card {i : Fin n // a i = true} + l.toNat := by
  rw [count_true_sum, count_true_sum, Fin.sum_univ_castSucc]
  simp

@[simp] theorem xCount_extend (a : Enhancement d) (l : Bool) :
    xCount (extendEnhancement hd j₀ a l) = xCount a + l.toNat := by
  let _ : Fintype (Circle a.1) := Fintype.ofFinite _
  let _ : Fintype (Circle (d := addCircle d) a.1) := Fintype.ofFinite _
  delta xCount
  rw [count_true_sum, count_true_sum]
  let e := circles hd j₀ a.1
  change (∑ c : Circle (d := addCircle d) a.1, ((e c).elim l a.2).toNat) = _
  rw [Equiv.sum_comp e (fun c => (c.elim l a.2).toNat), Fintype.sum_option, add_comm]
  rfl

@[simp] theorem homDegree_extend (a : Enhancement d) (l : Bool) :
    homDegree (extendEnhancement hd j₀ a l) = homDegree a := rfl

theorem quantumDegree_extend (a : Enhancement d) (l : Bool) :
    quantumDegree (extendEnhancement hd j₀ a l) = quantumDegree a + 1 - 2 * l.toNat := by
  delta quantumDegree
  change (Nat.card (Circle (d := addCircle d) a.1) : ℤ) - 2 * _ + _ + _ - _ = _
  rw [card_circles hd j₀, xCount_extend]
  push_cast
  change _ - _ + (ones a.1 : ℤ) + (d.word.countP (· > 0) : ℤ) - 2 * (d.word.countP (· < 0) : ℤ) = _
  ring

def basisEquiv (i : ℤ) : Basis d i × Bool ≃ Basis (addCircle d) i where
  toFun x := ⟨extendEnhancement hd j₀ x.1.val x.2, x.1.property⟩
  invFun z := (⟨((enhancements hd j₀).symm z.val).1, z.property⟩,
    ((enhancements hd j₀).symm z.val).2)
  left_inv := by
    rintro ⟨⟨a,ha⟩, l⟩
    have h := (enhancements hd j₀).symm_apply_apply (a,l)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact congrArg (fun x : Enhancement d × Bool => x.2) h
  right_inv z := Subtype.ext ((enhancements hd j₀).apply_symm_apply z.val)

private def Away {d : Diagram} (j : Crossing d) (s : Resolution d) (p : Node d) : Prop :=
  ∀ q : Node d, incident j q → circleOf s p ≠ circleOf s q

private def labelsOutside {d : Diagram} (j : Crossing d) (a z : Enhancement d) : Prop :=
  ∀ p : Node d, Away j a.1 p → a.2 (circleOf a.1 p) = z.2 (circleOf z.1 p)

private theorem incident_old (j : Crossing d) (p : Node d) :
    incident (d := addCircle d) j (includeNode p) ↔ incident j p := Iff.rfl

include hd in
private theorem incident_last (j i : Crossing d) : ¬incident (d := addCircle d) j (lastNode i) :=
  fun h => last_far hd j h.2

include hd j₀ in
private theorem old_eq (s : Resolution d) (p q : Node d) :
    circleOf (d := addCircle d) s (includeNode p) = circleOf (d := addCircle d) s (includeNode q) ↔
    circleOf s p = circleOf s q := by
  rw [← (circles hd j₀ s).injective.eq_iff, circles_old, circles_old, Option.some.injEq]

include hd j₀ in
private theorem last_ne_old (s : Resolution d) (i : Crossing d) (p : Node d) :
    circleOf (d := addCircle d) s (lastNode i) ≠ circleOf (d := addCircle d) s (includeNode p) := by
  rw [ne_eq, ← (circles hd j₀ s).injective.eq_iff, circles_old, circles_last]
  simp

include hd j₀ in
private theorem away_old (j : Crossing d) (s : Resolution d) (p : Node d) :
    Away (d := addCircle d) j s (includeNode p) ↔ Away j s p := by
  constructor
  · intro h q hq
    exact mt (old_eq hd j₀ s p q).mpr (h (includeNode q) ((incident_old j q).mpr hq))
  · rintro h ⟨i,k⟩ hq
    induction k using Fin.lastCases with
    | last => exact False.elim (incident_last hd j i hq)
    | cast v => exact mt (old_eq hd j₀ s p (i,v)).mp (h _ ((incident_old j (i,v)).mp hq))

include hd j₀ in
private theorem away_last (j i : Crossing d) (s : Resolution d) :
    Away (d := addCircle d) j s (lastNode i) := by
  rintro ⟨k,c⟩ hc
  induction c using Fin.lastCases with
  | last => exact False.elim (incident_last hd j k hc)
  | cast u => exact last_ne_old hd j₀ s i (k,u)

private theorem labelsOutside_extend (j : Crossing d) (a z : Enhancement d) (l t : Bool) :
    labelsOutside (d := addCircle d) j (extendEnhancement hd j₀ a l) (extendEnhancement hd j₀ z t) ↔
      labelsOutside j a z ∧ l = t := by
  constructor
  · intro h
    constructor
    · intro p hp
      simpa only [circles_old, Option.elim_some] using h (includeNode p) ((away_old hd j₀ j a.1 p).mpr hp)
    · simpa only [circles_last, Option.elim_none] using h (lastNode j₀) (away_last hd j₀ j j₀ a.1)
  · rintro ⟨h, rfl⟩ ⟨i,k⟩ hp
    induction k using Fin.lastCases with
    | last =>
      change (extendEnhancement hd j₀ a l).2 (circleOf _ (lastNode i)) =
        (extendEnhancement hd j₀ z l).2 (circleOf _ (lastNode i))
      rw [extend_label_last, extend_label_last]
    | cast c =>
      change (extendEnhancement hd j₀ a l).2 (circleOf _ (includeNode (i,c))) =
        (extendEnhancement hd j₀ z l).2 (circleOf _ (includeNode (i,c)))
      rw [extend_label_old, extend_label_old]
      exact h _ ((away_old hd j₀ j a.1 (i,c)).mp hp)

private theorem saddle_extend (j : Crossing d) (a z : Enhancement d) (l t : Bool) :
    saddleLabels (d := addCircle d) j (extendEnhancement hd j₀ a l) (extendEnhancement hd j₀ z t) ↔
      l = t ∧ saddleLabels j a z := by
  change (labelsOutside (d := addCircle d) j (extendEnhancement hd j₀ a l) (extendEnhancement hd j₀ z t) ∧ _) ↔
    l = t ∧ labelsOutside j a z ∧ _
  rw [labelsOutside_extend hd j₀, @and_comm (labelsOutside j a z) (l = t), and_assoc]
  apply and_congr_right
  rintro rfl
  apply and_congr_right
  intro _
  rw [card_circles hd j₀ a.1, card_circles hd j₀ z.1, xCount_extend, xCount_extend]
  omega

theorem coefficient_extend (a z : Enhancement d) (l t : Bool) :
    coefficient (extendEnhancement hd j₀ a l) (extendEnhancement hd j₀ z t) =
      if l = t then coefficient a z else 0 := by
  delta coefficient
  by_cases h : l = t
  · subst t
    rw [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro j _
    exact if_congr (and_congr Iff.rfl ((saddle_extend hd j₀ j a z l l).trans
      (and_iff_right rfl))) rfl rfl
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun hh => h ((saddle_extend hd j₀ j a z l t).mp hh.2).1)

end

end Submission.Obl.Piccirillo__leeRankUnusedStrand.Birth
