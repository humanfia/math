import Submission.Obl.RankRibbonSmoothingEuler.VertexSplit

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSmoothingEuler

open Equiv Submission.Lib.RibbonPermutation

/-- The chord intervals of an involution have no interleaving endpoints. -/
def Noncrossing {n : ℕ} (τ : Perm (Fin n)) : Prop :=
  ∀ i j, ¬ (i < j ∧ j < τ i ∧ τ i < τ j)

private theorem rotate_val_of_lt {n : ℕ} {x b : Fin n} (h : x < b) :
    (finRotate n x).val = x.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    apply coe_finRotate_of_ne_last
    intro he
    subst x
    exact (not_lt_of_ge (Fin.le_last b)) h

/-- A finite boundary path confined to an interval must exit at its other endpoint. -/
theorem sameCycle_interval {n : ℕ} (τ : Perm (Fin n)) (a b : Fin n)
    (hab : a < b) (hb : τ b = b)
    (hint : ∀ x, a < x → x < b → a < τ x ∧ τ x < b) :
    (τ * finRotate n).SameCycle a b := by
  let σ := τ * finRotate n
  have hstep (x : Fin n) (hx : a ≤ x ∧ x < b) : a < σ x ∧ σ x ≤ b := by
    have hr := rotate_val_of_lt hx.2
    have har : a < finRotate n x := by change a.val < _; omega
    have hrb : finRotate n x ≤ b := by change _ ≤ b.val; omega
    rcases lt_or_eq_of_le hrb with hlt | heq
    · exact ⟨(hint _ har hlt).1, le_of_lt (hint _ har hlt).2⟩
    · simpa only [σ, Perm.mul_apply, heq, hb] using (show a < b ∧ b ≤ b from ⟨hab, le_rfl⟩)
  change σ.SameCycle a b
  by_contra hnot
  have hiter (k : ℕ) : a ≤ (σ ^ k) a ∧ (σ ^ k) a < b := by
    induction k with
    | zero => simpa using (show a ≤ a ∧ a < b from ⟨le_rfl, hab⟩)
    | succ k ih =>
      have hh := hstep ((σ ^ k) a) ih
      have hne : σ ((σ ^ k) a) ≠ b := by
        intro he
        apply hnot
        exact ⟨((k + 1 : ℕ) : ℤ), by simpa only [zpow_natCast, pow_succ', Perm.mul_apply] using he⟩
      simpa only [pow_succ', Perm.mul_apply] using
        (show a ≤ σ ((σ ^ k) a) ∧ σ ((σ ^ k) a) < b from
          ⟨le_of_lt hh.1, lt_of_le_of_ne hh.2 hne⟩)
  obtain ⟨k, hk, _, he⟩ := (Perm.SameCycle.rfl (f := σ) (x := a)).exists_pow_eq''
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hh := (hstep ((σ ^ k) a) (hiter k)).1
  have he' : σ ((σ ^ k) a) = a := by simpa only [pow_succ', Perm.mul_apply] using he
  rw [he'] at hh
  exact (lt_irrefl a) hh

/-- No chord can leave the open interval bounded by a noncrossing chord. -/
theorem noncrossing_interval {n : ℕ} (τ : Perm (Fin n))
    (hinv : Function.Involutive τ) (hn : Noncrossing τ)
    (a x : Fin n) (hax : a < x) (hxb : x < τ a) :
    a < τ x ∧ τ x < τ a := by
  have hne₁ : τ x ≠ a := by
    intro he
    have := congrArg τ he
    rw [hinv] at this
    exact (ne_of_lt hxb) this
  have hne₂ : τ x ≠ τ a := τ.injective.ne (ne_of_gt hax)
  have hlow : a < τ x := by
    by_contra h
    have hlt : τ x < a := lt_of_le_of_ne (le_of_not_gt h) hne₁
    exact hn (τ x) a ⟨hlt, by simpa only [hinv x] using hax, by simpa only [hinv x] using hxb⟩
  refine ⟨hlow, ?_⟩
  by_contra h
  have hgt : τ a < τ x := lt_of_le_of_ne (le_of_not_gt h) hne₂.symm
  exact hn a x ⟨hax, hxb, hgt⟩

/-- Erasing a chord preserves noncrossing. -/
theorem noncrossing_unpair {n : ℕ} (τ : Perm (Fin n))
    (hinv : Function.Involutive τ) (hn : Noncrossing τ) (a : Fin n) :
    Noncrossing (swap a (τ a) * τ) := by
  intro i j hh
  have heq (x : Fin n) : (swap a (τ a) * τ) x = x ∨ (swap a (τ a) * τ) x = τ x := by
    by_cases hxa : x = a
    · subst x; exact Or.inl (by simp)
    · by_cases hxb : x = τ a
      · subst x; exact Or.inl (by simp only [Perm.mul_apply, hinv a, swap_apply_left])
      · exact Or.inr (swap_apply_of_ne_of_ne
          (fun h => hxb ((hinv x).symm.trans (congrArg τ h)))
          (τ.injective.ne hxa))
  rcases heq i with hi | hi
  · rw [hi] at hh; exact (not_lt_of_ge (le_of_lt hh.1)) hh.2.1
  · rcases heq j with hj | hj
    · rw [hj] at hh; exact (lt_asymm hh.2.1 hh.2.2)
    · rw [hi, hj] at hh; exact hn i j hh

/-- The two ports of an erased noncrossing chord lie on one resulting boundary cycle. -/
theorem sameCycle_unpair {n : ℕ} (τ : Perm (Fin n))
    (hinv : Function.Involutive τ) (hn : Noncrossing τ) (a : Fin n) (ha : a < τ a) :
    ((swap a (τ a) * τ) * finRotate n).SameCycle a (τ a) := by
  apply sameCycle_interval _ a (τ a) ha
  · simp only [Perm.mul_apply, hinv a, swap_apply_left]
  · intro x hax hxb
    have hx := noncrossing_interval τ hinv hn a x hax hxb
    have hne₁ : τ x ≠ a := ne_of_gt hx.1
    have hne₂ : τ x ≠ τ a := ne_of_lt hx.2
    simpa only [Perm.mul_apply, swap_apply_of_ne_of_ne hne₁ hne₂] using hx

/-- A map with no paired darts is spherical. -/
theorem spherical_one {D : Type*} [Fintype D] (ρ : Perm D) : Spherical 1 ρ := by
  unfold Spherical
  rw [card_cycles_one]
  simp only [one_mul, Components, componentSetoid_one, CycleClasses,
    Nat.card_eq_fintype_card]
  omega

/-- Adding a chord across one face of a spherical map preserves sphericity. -/
theorem spherical_pair_in_face {D : Type*} [Fintype D] [DecidableEq D]
    (β ρ : Perm D) (a b : D) (hab : a ≠ b)
    (ha : β a = a) (hb : β b = b)
    (hf : (β * ρ).SameCycle a b) (hs : Spherical β ρ) :
    Spherical (swap a b * β) ρ := by
  have hn : ¬ β.SameCycle a b := fun h => hab (h.eq_of_left ha)
  have he := card_cycles_swap_mul_of_not_same β a b hn
  have hface := card_cycles_swap_mul_of_same (β * ρ) a b hab hf
  have hcomp := card_components_swap_of_related β ρ a b ha hb
    (sameCycle_face_component β ρ hf)
  unfold Spherical at hs ⊢
  rw [mul_assoc]
  omega

/-- A noncrossing involution is a spherical one-vertex map, allowing fixed darts. -/
theorem spherical_noncrossing {n : ℕ} (β : Perm (Fin n))
    (hinv : Function.Involutive β) (hn : Noncrossing β) :
    Spherical β (finRotate n) := by
  classical
  by_cases hid : β = 1
  · subst β; exact spherical_one _
  · have hex : ∃ a, a < β a := by
      have hm : ∃ x, β x ≠ x := by
        by_contra! h
        exact hid (by apply Equiv.ext; intro x; exact h x)
      obtain ⟨x, hx⟩ := hm
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact ⟨β x, by simpa only [hinv x] using hlt⟩
      · exact ⟨x, hgt⟩
    obtain ⟨a, ha⟩ := hex
    let γ := swap a (β a) * β
    have hγ : Function.Involutive γ := unpair_involutive β hinv a
    have hsmall : γ.support.card < β.support.card :=
      Perm.card_support_swap_mul (ne_of_gt ha)
    have ih := spherical_noncrossing γ hγ (noncrossing_unpair β hinv hn a)
    have hγa : γ a = a := by simp [γ, Perm.mul_apply]
    have hγb : γ (β a) = β a := by simp only [γ, Perm.mul_apply, hinv a, swap_apply_left]
    have hc := spherical_pair_in_face γ (finRotate n) a (β a) (ne_of_lt ha)
      hγa hγb (sameCycle_unpair β hinv hn a ha) ih
    simpa only [γ, ← mul_assoc, swap_mul_self, one_mul] using hc
termination_by β.support.card

/-- Cutting along any noncrossing family of chords preserves a spherical map. -/
theorem spherical_cut_noncrossing {n : ℕ} (β τ : Perm (Fin n))
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hn : Noncrossing τ) (hs : Spherical β (finRotate n)) :
    Spherical β (τ * finRotate n) := by
  classical
  by_cases hid : τ = 1
  · simpa only [hid, one_mul] using hs
  · have hex : ∃ a, a < τ a := by
      have hm : ∃ x, τ x ≠ x := by
        by_contra! h
        exact hid (by apply Equiv.ext; intro x; exact h x)
      obtain ⟨x, hx⟩ := hm
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact ⟨τ x, by simpa only [hτ x] using hlt⟩
      · exact ⟨x, hgt⟩
    obtain ⟨a, ha⟩ := hex
    let γ := swap a (τ a) * τ
    have hγ : Function.Involutive γ := unpair_involutive τ hτ a
    have hsmall : γ.support.card < τ.support.card :=
      Perm.card_support_swap_mul (ne_of_gt ha)
    have ih := spherical_cut_noncrossing β γ hβ hγ (noncrossing_unpair τ hτ hn a) hs
    have hc := spherical_split_vertex β (γ * finRotate n) hβ a (τ a) (ne_of_lt ha)
      (sameCycle_unpair τ hτ hn a ha) ih
    simpa only [γ, ← mul_assoc, swap_mul_self, one_mul] using hc
termination_by τ.support.card

/-- Two noncrossing chord systems on opposite sides give a spherical rotation system. -/
theorem spherical_two_noncrossing {n : ℕ} (β τ : Perm (Fin n))
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hnβ : Noncrossing β) (hnτ : Noncrossing τ) :
    Spherical β (τ * finRotate n) :=
  spherical_cut_noncrossing β τ hβ hτ hnτ (spherical_noncrossing β hβ hnβ)

end Submission.Obl.RankRibbonSmoothingEuler
