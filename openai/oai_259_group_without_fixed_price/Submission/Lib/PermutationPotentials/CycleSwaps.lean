import Mathlib

/-!
# Cycle joins and splits under a transposition

Includes singleton cycles. The explicit quotient equivalence for joining cycles
is used to count the cycles without assuming a preexisting ribbon-map API.

Developed in this workspace for o024, session x0082.
Adapted from: here:o024
-/

set_option autoImplicit false

namespace Submission.Lib.PermutationPotentials.CycleSwaps

noncomputable section

variable {D : Type*} [DecidableEq D]

/-- Until a cycle closes, a swap into another cycle does not change its orbit. -/
theorem swap_mul_pow_of_lt (f : Equiv.Perm D) (x y : D)
    (hxy : ¬ f.SameCycle x y) (k : ℕ) (hk : k < Function.minimalPeriod f x) :
    ((Equiv.swap x y * f) ^ k) x = (f ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    change Equiv.swap x y (f ((f ^ k) x)) = (f ^ (k + 1)) x
    have hpow : f ((f ^ k) x) = (f ^ (k + 1)) x := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hpow]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro hx
      have hp : Function.IsPeriodicPt f (k + 1) x := by
        simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using hx
      have := hp.eq_zero_of_lt_minimalPeriod hk
      omega
    · intro hy
      apply hxy
      exact ⟨(k + 1 : ℕ), by simpa only [zpow_natCast] using hy⟩

/-- Swapping into another cycle joins the two swapped points. -/
theorem sameCycle_swap_mul_of_not_sameCycle [Finite D] (f : Equiv.Perm D) (x y : D)
    (hxy : ¬ f.SameCycle x y) : (Equiv.swap x y * f).SameCycle x y := by
  have hm : 0 < Function.minimalPeriod f x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts x)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  refine ⟨(k + 1 : ℕ), ?_⟩
  simp only [zpow_natCast]
  rw [pow_succ', Equiv.Perm.mul_apply, swap_mul_pow_of_lt f x y hxy k (by omega)]
  change Equiv.swap x y (f ((f ^ k) x)) = y
  have hreturn : f ((f ^ k) x) = x := by
    calc
      _ = (f ^ (k + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
      _ = x := by
        simpa only [hk, Nat.succ_eq_add_one, ← Equiv.Perm.coe_pow] using
          (Function.iterate_minimalPeriod (f := f) (x := x))
  rw [hreturn]
  exact Equiv.swap_apply_left x y

/-- Every old cycle remains in one new cycle when the swapped points are joined. -/
theorem sameCycle_mono_swap_mul [Finite D] (f : Equiv.Perm D) (x y : D)
    (hxy : (Equiv.swap x y * f).SameCycle x y) {a b : D}
    (hab : f.SameCycle a b) : (Equiv.swap x y * f).SameCycle a b := by
  let g : Equiv.Perm D := Equiv.swap x y * f
  have hn : ∀ a, g.SameCycle a (f a) := by
    intro a
    have ha : g.SameCycle a (g a) :=
      Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl g a)
    by_cases hx : f a = x
    · have hg : g a = y := by simp [g, Equiv.Perm.mul_apply, hx]
      exact (ha.trans (hg ▸ hxy.symm)).trans (hx.symm.sameCycle g)
    · by_cases hy : f a = y
      · have hg : g a = x := by simp [g, Equiv.Perm.mul_apply, hy]
        exact (ha.trans (hg ▸ hxy)).trans (hy.symm.sameCycle g)
      · simpa only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy] using ha
  obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction k with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ k ih =>
    simpa only [pow_succ', Equiv.Perm.mul_apply] using ih.trans (hn ((f ^ k) a))

/-- The cycles of a permutation, including its fixed points. -/
abbrev Cycles (f : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid f)

def classOf (f : Equiv.Perm D) (a : D) : Cycles f := Quotient.mk _ a

omit [DecidableEq D] in
@[simp] theorem classOf_apply (f : Equiv.Perm D) (a : D) : classOf f (f a) = classOf f a := by
  apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl f a)

/-- Identify the `y` cycle with the `x` cycle. -/
def collapseClass (f : Equiv.Perm D) (x y : D) (c : Cycles f) : Cycles f := by
  classical
  exact if c = classOf f y then classOf f x else c

@[simp] theorem collapseClass_swap (f : Equiv.Perm D) (x y a : D) :
    collapseClass f x y (classOf f (Equiv.swap x y a)) =
      collapseClass f x y (classOf f a) := by
  classical
  by_cases hx : a = x
  · subst a
    simp [collapseClass]
  · by_cases hy : a = y
    · subst a
      simp [collapseClass]
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem collapseClass_step (f : Equiv.Perm D) (x y a : D) :
    collapseClass f x y (classOf f ((Equiv.swap x y * f) a)) =
      collapseClass f x y (classOf f a) := by
  change collapseClass f x y (classOf f (Equiv.swap x y (f a))) = _
  rw [collapseClass_swap, classOf_apply]

/-- The new cycle relation is exactly equality after identifying the two old cycles. -/
theorem sameCycle_swap_mul_iff_collapse [Finite D] (f : Equiv.Perm D) (x y a b : D)
    (hjoin : (Equiv.swap x y * f).SameCycle x y) :
    (Equiv.swap x y * f).SameCycle a b ↔
      collapseClass f x y (classOf f a) = collapseClass f x y (classOf f b) := by
  classical
  constructor
  · intro hab
    obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, collapseClass_step]
      exact ih
  · intro heq
    have hm : ∀ {c d : D}, f.SameCycle c d → (Equiv.swap x y * f).SameCycle c d :=
      fun h => sameCycle_mono_swap_mul f x y hjoin h
    by_cases ha : classOf f a = classOf f y
    · by_cases hb : classOf f b = classOf f y
      · exact hm (Quotient.exact (ha.trans hb.symm))
      · have hbx : classOf f b = classOf f x := by
          simpa [collapseClass, ha, hb] using heq.symm
        exact (hm (Quotient.exact ha)).trans
          (hjoin.symm.trans (hm (Quotient.exact hbx)).symm)
    · by_cases hb : classOf f b = classOf f y
      · have hax : classOf f a = classOf f x := by
          simpa [collapseClass, ha, hb] using heq
        exact (hm (Quotient.exact hax)).trans
          (hjoin.trans (hm (Quotient.exact hb)).symm)
      · have hc : classOf f a = classOf f b := by
          simpa [collapseClass, ha, hb] using heq
        exact hm (Quotient.exact hc)

/-- Joining two different cycles removes exactly one cycle class. -/
def cyclesSwapMulEquiv [Finite D] (f : Equiv.Perm D) (x y : D)
    (hxy : ¬ f.SameCycle x y) :
    Cycles (Equiv.swap x y * f) ≃ {c : Cycles f // c ≠ classOf f y} := by
  classical
  have hne : classOf f x ≠ classOf f y := fun heq => hxy (Quotient.exact heq)
  have hjoin := sameCycle_swap_mul_of_not_sameCycle f x y hxy
  have hn : ∀ c, collapseClass f x y c ≠ classOf f y := by
    intro c
    dsimp only [collapseClass]
    split_ifs with h
    · exact hne
    · exact h
  let t : Cycles (Equiv.swap x y * f) → {c : Cycles f // c ≠ classOf f y} :=
    Quotient.lift (fun a => ⟨collapseClass f x y (classOf f a), hn _⟩)
      (fun a b h => Subtype.ext ((sameCycle_swap_mul_iff_collapse f x y a b hjoin).mp h))
  apply Equiv.ofBijective t
  constructor
  · intro A B heq
    induction A using Quotient.inductionOn with
    | h a =>
      induction B using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        apply (sameCycle_swap_mul_iff_collapse f x y a b hjoin).mpr
        exact congrArg Subtype.val heq
  · intro c
    refine ⟨Quotient.mk _ c.val.out, Subtype.ext ?_⟩
    change collapseClass f x y (classOf f c.val.out) = c.val
    have hc : classOf f c.val.out = c.val := Quotient.out_eq c.val
    rw [hc, collapseClass, if_neg c.property]

/-- A transposition between different cycles decreases their total number by one. -/
theorem card_cycles_swap_mul_of_not_sameCycle [Finite D] (f : Equiv.Perm D) (x y : D)
    (hxy : ¬ f.SameCycle x y) :
    Nat.card (Cycles (Equiv.swap x y * f)) + 1 = Nat.card (Cycles f) := by
  classical
  let := Fintype.ofFinite D
  have hcard : Fintype.card (Cycles (Equiv.swap x y * f)) = Fintype.card (Cycles f) - 1 := by
    rw [Fintype.card_congr (cyclesSwapMulEquiv f x y hxy), Fintype.card_subtype_compl]
    simp
  have hpos : 0 < Fintype.card (Cycles f) :=
    Fintype.card_pos_iff.mpr ⟨classOf f x⟩
  simp only [Nat.card_eq_fintype_card]
  omega

/-- A swap leaves the prefix before its first endpoint hit unchanged. -/
theorem swap_mul_pow_before_hit (f : Equiv.Perm D) (x y : D) (k : ℕ)
    (hk : k < Function.minimalPeriod f x) (hy : (f ^ k) x = y)
    (j : ℕ) (hj : j < k) : ((Equiv.swap x y * f) ^ j) x = (f ^ j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    change Equiv.swap x y (f ((f ^ j) x)) = (f ^ (j + 1)) x
    have hpow : f ((f ^ j) x) = (f ^ (j + 1)) x := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hpow]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro heq
      have hp : Function.IsPeriodicPt f (j + 1) x := by
        simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using heq
      have := hp.eq_zero_of_lt_minimalPeriod (by omega : j + 1 < Function.minimalPeriod f x)
      omega
    · intro heq
      have hjm : j + 1 < Function.minimalPeriod f x := by omega
      have hi : j + 1 = k :=
        Function.iterate_injOn_Iio_minimalPeriod hjm hk
          (by simpa only [← Equiv.Perm.coe_pow] using heq.trans hy.symm)
      omega

/-- Swapping two distinct points in the same cycle separates them. -/
theorem not_sameCycle_swap_mul_of_sameCycle [Finite D] (f : Equiv.Perm D) (x y : D)
    (hxy : x ≠ y) (hsame : f.SameCycle x y) :
    ¬ (Equiv.swap x y * f).SameCycle x y := by
  have hm : 0 < Function.minimalPeriod f x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts x)
  obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
  let k := n % Function.minimalPeriod f x
  have hk : k < Function.minimalPeriod f x := Nat.mod_lt _ hm
  have hy : (f ^ k) x = y := by
    simpa only [Equiv.Perm.coe_pow] using
      (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := n)).trans hn
  have hk0 : k ≠ 0 := by
    intro heq
    exact hxy (by simpa only [heq, pow_zero, Equiv.Perm.one_apply] using hy)
  let g : Equiv.Perm D := Equiv.swap x y * f
  have hret : (g ^ k) x = x := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have he : (g ^ j) x = (f ^ j) x :=
      swap_mul_pow_before_hit f x y k hk hy j (by omega)
    rw [hj, pow_succ', Equiv.Perm.mul_apply, he]
    change Equiv.swap x y (f ((f ^ j) x)) = x
    have hval : f ((f ^ j) x) = y := by
      calc
        _ = (f ^ k) x := by simp only [hj, pow_succ', Equiv.Perm.mul_apply]
        _ = y := hy
    rw [hval, Equiv.swap_apply_right]
  have hp : Function.IsPeriodicPt g k x := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using hret
  intro hnew
  obtain ⟨r, hr⟩ := hnew.exists_nat_pow_eq
  have hrk : r % k < k := Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)
  have hmod : (g ^ (r % k)) x = (g ^ r) x := by
    simpa only [Equiv.Perm.coe_pow] using hp.iterate_mod_apply r
  have hhit : (f ^ (r % k)) x = y := by
    rw [← swap_mul_pow_before_hit f x y k hk hy (r % k) hrk]
    exact hmod.trans hr
  have hrm : r % k < Function.minimalPeriod f x := hrk.trans hk
  have hi : r % k = k :=
    Function.iterate_injOn_Iio_minimalPeriod hrm hk
      (by simpa only [← Equiv.Perm.coe_pow] using hhit.trans hy.symm)
  omega

/-- A transposition within one cycle increases the number of cycles by one. -/
theorem card_cycles_swap_mul_of_sameCycle [Finite D] (f : Equiv.Perm D) (x y : D)
    (hxy : x ≠ y) (hsame : f.SameCycle x y) :
    Nat.card (Cycles (Equiv.swap x y * f)) = Nat.card (Cycles f) + 1 := by
  have hnot := not_sameCycle_swap_mul_of_sameCycle f x y hxy hsame
  have hcard := card_cycles_swap_mul_of_not_sameCycle (Equiv.swap x y * f) x y hnot
  have hgg : Equiv.swap x y * (Equiv.swap x y * f) = f := by
    ext a
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  simpa only [hgg] using hcard.symm

end
end Submission.Lib.PermutationPotentials.CycleSwaps
