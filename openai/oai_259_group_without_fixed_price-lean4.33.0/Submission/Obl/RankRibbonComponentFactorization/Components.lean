import Submission.Lib.PermutationPotentials.CycleSwaps

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

noncomputable section

variable {D : Type*}

abbrev Connected (α ρ : Equiv.Perm D) : D → D → Prop :=
  Relation.EqvGen (fun i j => j = α i ∨ j = ρ i)

abbrev Components (α ρ : Equiv.Perm D) :=
  Quotient (Relation.EqvGen.setoid (fun i j : D => j = α i ∨ j = ρ i))

abbrev Cycles (ρ : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid ρ)

def vertex (ρ : Equiv.Perm D) (i : D) : Cycles ρ := Quotient.mk _ i

def component (α ρ : Equiv.Perm D) (i : D) : Components α ρ := Quotient.mk _ i

namespace Connected

theorem symm {α ρ : Equiv.Perm D} {a b : D} (h : Connected α ρ a b) :
    Connected α ρ b a := Relation.EqvGen.symm _ _ h

theorem trans {α ρ : Equiv.Perm D} {a b c : D}
    (h : Connected α ρ a b) (h' : Connected α ρ b c) : Connected α ρ a c :=
  Relation.EqvGen.trans _ _ _ h h'

end Connected

theorem connected_alpha (α ρ : Equiv.Perm D) (i : D) : Connected α ρ i (α i) :=
  .rel _ _ (Or.inl rfl)

theorem connected_rho (α ρ : Equiv.Perm D) (i : D) : Connected α ρ i (ρ i) :=
  .rel _ _ (Or.inr rfl)

theorem connected_of_sameCycle [Finite D] (α ρ : Equiv.Perm D) {i j : D}
    (h : ρ.SameCycle i j) : Connected α ρ i j := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    simpa only [pow_succ', Equiv.Perm.mul_apply] using
      ih.trans (connected_rho α ρ ((ρ ^ n) i))

variable [DecidableEq D]

abbrev cut (f : Equiv.Perm D) (x y : D) : Equiv.Perm D := Equiv.swap x y * f

theorem cut_cut (f : Equiv.Perm D) (x y : D) : cut (cut f x y) x y = f := by
  ext a
  simp only [cut, Equiv.Perm.mul_apply, Equiv.swap_apply_self]

theorem connected_cut_le (α ρ : Equiv.Perm D) (x y : D)
    (hxy : Connected α ρ x y) : Connected (cut α x y) (cut ρ x y) ≤ Connected α ρ := by
  apply Relation.EqvGen.eqvGen_le
  intro a b hb
  have hs : ∀ t, Connected α ρ t (Equiv.swap x y t) := by
    intro t
    by_cases hx : t = x
    · subst t; simpa using hxy
    by_cases hy : t = y
    · subst t; simpa using hxy.symm
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
    exact .refl _
  rcases hb with rfl | rfl
  · exact (connected_alpha α ρ a).trans (hs _)
  · exact (connected_rho α ρ a).trans (hs _)

theorem connected_cut_eq (α ρ : Equiv.Perm D) (x y : D)
    (hold : Connected α ρ x y)
    (hnew : Connected (cut α x y) (cut ρ x y) x y) :
    Connected (cut α x y) (cut ρ x y) = Connected α ρ := by
  apply le_antisymm (connected_cut_le α ρ x y hold)
  simpa only [cut_cut] using connected_cut_le (cut α x y) (cut ρ x y) x y hnew

/-- Collapse the two component classes meeting the cut edge. -/
def collapseComponent (α ρ : Equiv.Perm D) (x y : D) (c : Components α ρ) :
    Components α ρ := by
  classical
  exact if c = component α ρ y then component α ρ x else c

theorem collapseComponent_swap (α ρ : Equiv.Perm D) (x y t : D) :
    collapseComponent α ρ x y (component α ρ (Equiv.swap x y t)) =
      collapseComponent α ρ x y (component α ρ t) := by
  classical
  by_cases hx : t = x
  · subst t; simp [collapseComponent]
  by_cases hy : t = y
  · subst t; simp [collapseComponent]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem collapseComponent_step (α ρ : Equiv.Perm D) (x y a : D) :
    collapseComponent (cut α x y) (cut ρ x y) x y (component (cut α x y) (cut ρ x y) (α a)) =
      collapseComponent (cut α x y) (cut ρ x y) x y (component (cut α x y) (cut ρ x y) a) := by
  have he : α a = Equiv.swap x y (cut α x y a) := by
    simp only [cut, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  rw [he, collapseComponent_swap]
  congr 1
  exact Quotient.sound (connected_alpha _ _ a).symm

theorem connected_iff_collapse (α ρ : Equiv.Perm D) (x y : D)
    (hxy : Connected α ρ x y) (a b : D) :
    Connected α ρ a b ↔
      collapseComponent (cut α x y) (cut ρ x y) x y
          (component (cut α x y) (cut ρ x y) a) =
        collapseComponent (cut α x y) (cut ρ x y) x y
          (component (cut α x y) (cut ρ x y) b) := by
  classical
  let A := cut α x y
  let P := cut ρ x y
  have hm : Connected A P ≤ Connected α ρ := connected_cut_le α ρ x y hxy
  constructor
  · intro hab
    induction hab with
    | rel a b hb =>
      rcases hb with rfl | rfl
      · exact collapseComponent_step α ρ x y a |>.symm
      · have he : ρ a = Equiv.swap x y (P a) := by
          simp only [P, cut, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
        rw [he, collapseComponent_swap]
        congr 1
        exact Quotient.sound (connected_rho A P a)
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro heq
    change collapseComponent A P x y (component A P a) =
      collapseComponent A P x y (component A P b) at heq
    by_cases ha : component A P a = component A P y
    · by_cases hb : component A P b = component A P y
      · exact hm _ _ (Quotient.exact (ha.trans hb.symm))
      · have hbx : component A P b = component A P x := by
          simpa [collapseComponent, ha, hb] using heq.symm
        exact (hm _ _ (Quotient.exact ha)).trans
          (hxy.symm.trans (hm _ _ (Quotient.exact hbx)).symm)
    · by_cases hb : component A P b = component A P y
      · have hax : component A P a = component A P x := by
          simpa [collapseComponent, ha, hb] using heq
        exact (hm _ _ (Quotient.exact hax)).trans
          (hxy.trans (hm _ _ (Quotient.exact hb)).symm)
      · have hc : component A P a = component A P b := by
          simpa [collapseComponent, ha, hb] using heq
        exact hm _ _ (Quotient.exact hc)

/-- Deleting one edge can create at most one additional component. -/
theorem card_components_cut [Finite D] (α ρ : Equiv.Perm D) (x y : D)
    (hxy : Connected α ρ x y)
    (hnot : ¬ Connected (cut α x y) (cut ρ x y) x y) :
    Nat.card (Components (cut α x y) (cut ρ x y)) = Nat.card (Components α ρ) + 1 := by
  classical
  let A := cut α x y
  let P := cut ρ x y
  have hne : component A P x ≠ component A P y := fun h => hnot (Quotient.exact h)
  have hn : ∀ c, collapseComponent A P x y c ≠ component A P y := by
    intro c
    simp only [collapseComponent]
    split_ifs with h
    · exact hne
    · exact h
  let t : Components α ρ → {c : Components A P // c ≠ component A P y} :=
    Quotient.lift (fun a => ⟨collapseComponent A P x y (component A P a), hn _⟩)
      (fun a b h => Subtype.ext ((connected_iff_collapse α ρ x y hxy a b).mp h))
  have ht : Function.Bijective t := by
    constructor
    · intro a b heq
      induction a using Quotient.inductionOn with
      | h a =>
        induction b using Quotient.inductionOn with
        | h b =>
          exact Quotient.sound ((connected_iff_collapse α ρ x y hxy a b).mpr
            (congrArg Subtype.val heq))
    · intro c
      refine ⟨Quotient.mk _ c.val.out, Subtype.ext ?_⟩
      change collapseComponent A P x y (component A P c.val.out) = c.val
      have hc : component A P c.val.out = c.val := Quotient.out_eq c.val
      rw [hc, collapseComponent, if_neg c.property]
  let := Fintype.ofFinite D
  have hc := Fintype.card_congr (Equiv.ofBijective t ht)
  rw [Fintype.card_subtype_compl] at hc
  have hp : 0 < Fintype.card (Components A P) := Fintype.card_pos_iff.mpr ⟨component A P y⟩
  change Nat.card (Components A P) = Nat.card (Components α ρ) + 1
  simp only [Nat.card_eq_fintype_card]
  simp only [Fintype.card_unique] at hc
  have hsing : Fintype.card {c : Components A P // ¬ c ≠ component A P y} = 1 := by
    simp only [not_not]
    exact Fintype.card_unique
  omega

theorem card_components_cut_le [Finite D] (α ρ : Equiv.Perm D) (x y : D)
    (hxy : Connected α ρ x y) :
    Nat.card (Components (cut α x y) (cut ρ x y)) ≤ Nat.card (Components α ρ) + 1 := by
  classical
  by_cases hnew : Connected (cut α x y) (cut ρ x y) x y
  · have he := connected_cut_eq α ρ x y hxy hnew
    have hs : Relation.EqvGen.setoid (fun i j : D => j = cut α x y i ∨ j = cut ρ x y i) =
        Relation.EqvGen.setoid (fun i j : D => j = α i ∨ j = ρ i) :=
      Setoid.ext fun a b => (congrFun (congrFun he a) b).to_iff
    simp only [Components, hs]
    omega
  · rw [card_components_cut α ρ x y hxy hnew]

end
end Submission.Obl.RankRibbonComponentFactorization
