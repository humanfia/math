import Submission.Lib.LeeSaddles.Orbits

namespace Submission.Lib.LeeSaddles

open Submission.Lib.BraidLee

variable {b : KnotBraid}

abbrev Affected (j : Crossing b) (s : Resolution b) := {c : Circle s // Meets j s c}
abbrev Unaffected (j : Crossing b) (s : Resolution b) := {c : Circle s // ¬ Meets j s c}

def AgreeOutside {j : Crossing b} {s t : Resolution b} (h : AgreeOff j s t)
    (a : Circle s → Bool) (z : Circle t → Bool) : Prop :=
  ∀ c : Unaffected j s, a c.val = z (offEquiv h c).val

theorem offEquiv_node {j : Crossing b} {s t : Resolution b} (h : AgreeOff j s t)
    (p : Node b) (hp : ¬ Meets j s (circleOf s p)) :
    (offEquiv h ⟨circleOf s p, hp⟩).val = circleOf t p := by
  change circleOf t (circleOf s p).out = circleOf t p
  exact (circle_eq_of_off h (hp.imp (meets_iff h p).mpr) (circleOf s p).out_eq.symm).symm

theorem agreeOutside_iff {j : Crossing b} {s t : Resolution b} (h : AgreeOff j s t)
    (a : Circle s → Bool) (z : Circle t → Bool) :
    AgreeOutside h a z ↔
      ∀ p : Node b, (∀ q : Node b, incident j q → circleOf s p ≠ circleOf s q) →
        a (circleOf s p) = z (circleOf t p) := by
  constructor
  · intro ha p hp
    have hc : ¬ Meets j s (circleOf s p) := fun ⟨q, hq, hqp⟩ => hp q hq hqp.symm
    exact (ha ⟨_, hc⟩).trans (congrArg z (offEquiv_node h p hc))
  · intro ha c
    have hx := ha c.val.out (fun q hq heq => c.property ⟨q, hq, heq.symm.trans c.val.out_eq⟩)
    change a c.val = z (circleOf t c.val.out)
    rwa [show circleOf s c.val.out = c.val from c.val.out_eq] at hx

private def leftAffected (j : Crossing b) (s : Resolution b) : Affected j s :=
  ⟨_, (meets_iff_source j s _).mpr (Or.inl rfl)⟩

private def rightAffected (j : Crossing b) (s : Resolution b) : Affected j s :=
  ⟨_, (meets_iff_source j s _).mpr (Or.inr rfl)⟩

noncomputable def singleAffected {j : Crossing b} {s : Resolution b}
    (h : leftCircle j s = rightCircle j s) : Unit ≃ Affected j s :=
  Equiv.ofBijective (fun _ => leftAffected j s) ⟨fun _ _ _ => Subsingleton.elim _ _, by
    rintro ⟨c, hc⟩
    exact ⟨(), Subtype.ext (((meets_iff_source j s _).mp hc).elim Eq.symm (fun he => h.trans he.symm))⟩⟩

noncomputable def pairAffected {j : Crossing b} {s : Resolution b}
    (h : leftCircle j s ≠ rightCircle j s) : Bool ≃ Affected j s :=
  Equiv.ofBijective (fun x : Bool => if x then rightAffected j s else leftAffected j s) ⟨by
    rintro (_ | _) (_ | _) he <;> try rfl
    · exact (h (congrArg Subtype.val he)).elim
    · exact (h (congrArg Subtype.val he.symm)).elim, by
    rintro ⟨c, hc⟩
    rcases (meets_iff_source j s _).mp hc with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩⟩

noncomputable def circleChart {j : Crossing b} {s : Resolution b} {I D : Type*}
    (e : I ≃ Affected j s) (d : D ≃ Unaffected j s) : I ⊕ D ≃ Circle s := by
  classical
  exact (e.sumCongr d).trans (Equiv.sumCompl (Meets j s))

noncomputable def countTrue {α : Type*} (f : α → Bool) : ℕ := Nat.card {x // f x = true}

theorem countTrue_reindex {α β : Type*} (e : α ≃ β) (f : β → Bool) :
    countTrue (fun i => f (e i)) = countTrue f :=
  Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem countTrue_chart {α I D : Type*} [Finite I] [Finite D] (e : I ⊕ D ≃ α) (f : α → Bool) :
    countTrue f = countTrue (fun i => f (e (.inl i))) + countTrue (fun d => f (e (.inr d))) := by
  rw [← countTrue_reindex e f, countTrue, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl

theorem countTrue_unit (f : Unit → Bool) : countTrue f = (f ()).toNat := by
  classical
  rw [countTrue, Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases h : f () <;> simp [Finset.univ_unique, h]

theorem countTrue_bool (f : Bool → Bool) : countTrue f = (f false).toNat + (f true).toNat := by
  classical
  rw [countTrue, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
  cases h₁ : f false <;> cases h₂ : f true <;> simp [Finset.filter_insert, Finset.filter_singleton, h₁, h₂]

open scoped Classical in
theorem xCount_local (j : Crossing b) (s : Resolution b) (a : Circle s → Bool) :
    xCount ⟨s, a⟩ = (if leftCircle j s = rightCircle j s then (a (leftCircle j s)).toNat
      else (a (leftCircle j s)).toNat + (a (rightCircle j s)).toNat) +
      countTrue (fun c : Unaffected j s => a c.val) := by
  classical
  change countTrue a = _
  split_ifs with he
  · rw [countTrue_chart (circleChart (singleAffected he) (Equiv.refl _)) a, countTrue_unit]
    rfl
  · rw [countTrue_chart (circleChart (pairAffected he) (Equiv.refl _)) a, countTrue_bool]
    rfl

private theorem count_outside_eq {j : Crossing b} {s t : Resolution b} {h : AgreeOff j s t}
    {a : Circle s → Bool} {z : Circle t → Bool} (ha : AgreeOutside h a z) :
    countTrue (fun c : Unaffected j s => a c.val) = countTrue (fun c : Unaffected j t => z c.val) := by
  rw [← countTrue_reindex (offEquiv h) (fun c => z c.val)]
  exact congrArg countTrue (funext ha)

/-- Local multiplication in the basis 1, X of ℚ[X]/(X²−1). -/
theorem saddle_merge {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t)
    (hm : leftCircle j s ≠ rightCircle j s) (a : Circle s → Bool) (z : Circle t → Bool) :
    saddleLabels j ⟨s, a⟩ ⟨t, z⟩ ↔ AgreeOutside he.2.2 a z ∧
      (a (leftCircle j s) ^^ a (rightCircle j s)) = z (leftCircle j t) := by
  have hc := (card_edge_of_source he).2 hm
  have ht := (source_circle_eq_toggle he).mpr hm
  change leftCircle j t = rightCircle j t at ht
  change (_ ∧ (_ ∧ _ ∨ _ ∧ _)) ↔ _
  rw [← agreeOutside_iff he.2.2 a z]
  apply and_congr_right
  intro ho
  have hn := count_outside_eq ho
  have h₁ := xCount_local j s a
  have h₂ := xCount_local j t z
  simp only [ite_eq_left ht, ite_eq_right hm] at h₁ h₂
  simp only [hc, h₁, h₂, hn, true_and]
  cases a (leftCircle j s) <;> cases a (rightCircle j s) <;> cases z (leftCircle j t) <;>
    simp <;> omega

/-- Local comultiplication. The parity of the two output labels is opposite to
the input label, giving Δ(1) = 1⊗X + X⊗1 and Δ(X) = X⊗X + 1⊗1. -/
theorem saddle_split {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t)
    (hm : leftCircle j s = rightCircle j s) (a : Circle s → Bool) (z : Circle t → Bool) :
    saddleLabels j ⟨s, a⟩ ⟨t, z⟩ ↔ AgreeOutside he.2.2 a z ∧
      (z (leftCircle j t) ^^ z (rightCircle j t)) = !(a (leftCircle j s)) := by
  have hc := (card_edge_of_source he).1 hm
  have ht := (source_circle_eq_toggle he).not.mpr (not_not.mpr hm)
  change leftCircle j t ≠ rightCircle j t at ht
  change (_ ∧ (_ ∧ _ ∨ _ ∧ _)) ↔ _
  rw [← agreeOutside_iff he.2.2 a z]
  apply and_congr_right
  intro ho
  have hn := count_outside_eq ho
  have h₁ := xCount_local j s a
  have h₂ := xCount_local j t z
  simp only [ite_eq_left hm, ite_eq_right ht] at h₁ h₂
  simp only [hc, h₁, h₂, hn, true_and]
  cases z (leftCircle j t) <;> cases z (rightCircle j t) <;> cases a (leftCircle j s) <;>
    simp <;> omega

/-- A coloring in the idempotent basis can be read as a coloring of the nodes. -/
def SameColoring {s t : Resolution b} (a : Circle s → Bool) (z : Circle t → Bool) : Prop :=
  ∀ p : Node b, a (circleOf s p) = z (circleOf t p)

/-- A coloring survives the edge exactly when its value is constant throughout
the saddle and the labels agree on every unaffected circle. -/
theorem sameColoring_iff {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t)
    (a : Circle s → Bool) (z : Circle t → Bool) :
    SameColoring a z ↔ AgreeOutside he.2.2 a z ∧
      a (leftCircle j s) = z (leftCircle j t) ∧ a (rightCircle j s) = z (leftCircle j t) ∧
      z (rightCircle j t) = z (leftCircle j t) := by
  constructor
  · intro ha
    have hl : a (leftCircle j s) = z (leftCircle j t) := ha (sourceLeft j)
    have hr : a (rightCircle j s) = z (rightCircle j t) := ha (sourceRight j)
    refine ⟨(agreeOutside_iff _ _ _).mpr (fun p _ => ha p), hl, ?_⟩
    by_cases hm : leftCircle j s = rightCircle j s
    · rw [← hm] at hr ⊢
      exact ⟨hl, hr.symm.trans hl⟩
    · have ht : leftCircle j t = rightCircle j t := (source_circle_eq_toggle he).mpr hm
      exact ⟨hr.trans (congrArg z ht.symm), congrArg z ht.symm⟩
  · rintro ⟨ho, hl, hr, ht⟩ p
    by_cases hp : Meets j s (circleOf s p)
    · have hq := (meets_iff he.2.2 p).mp hp
      have hp' := (meets_iff_source j s _).mp hp
      have hq' := (meets_iff_source j t _).mp hq
      change _ = leftCircle j s ∨ _ = rightCircle j s at hp'
      change _ = leftCircle j t ∨ _ = rightCircle j t at hq'
      rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;> simp only [hp', hq', ht, hl, hr]
    · apply (agreeOutside_iff _ _ _).mp ho p
      exact fun q hq heq => hp ⟨q, hq, heq.symm⟩

end Submission.Lib.LeeSaddles
