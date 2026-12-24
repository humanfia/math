import Submission.Obl.RankRibbonVertexPotential.PairRemoval

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.RankRibbonVertexPotential

noncomputable section

variable {D H : Type*} [Fintype D] [DecidableEq D] [Group H]

/-- The two unpaired darts have unit labels. -/
def clearPair (α : Equiv.Perm D) (z : D → H) (x i : D) : H :=
  if i = x ∨ i = α x then 1 else z i

@[simp] theorem clearPair_self (α : Equiv.Perm D) (z : D → H) (x : D) :
    clearPair α z x x = 1 := by simp [clearPair]

@[simp] theorem clearPair_pair (α : Equiv.Perm D) (z : D → H) (x : D) :
    clearPair α z x (α x) = 1 := by simp [clearPair]

 theorem clearPair_of_ne (α : Equiv.Perm D) (z : D → H) (x i : D)
    (hix : i ≠ x) (hiy : i ≠ α x) :
    clearPair α z x i = z i := by simp [clearPair, hix, hiy]

 theorem clearPair_inverse (α : Equiv.Perm D) (z : D → H)
    (hα : ∀ i, α (α i) = i) (hz : ∀ i, z (α i) = (z i)⁻¹) (x i : D) :
    clearPair α z x (removePair α x i) = (clearPair α z x i)⁻¹ := by
  by_cases hix : i = x
  · subst i
    simp
  by_cases hiy : i = α x
  · subst i
    simp [removePair_apply_pair α hα]
  have hax : α i ≠ x := fun hi => hiy (by simpa only [hα] using congrArg α hi)
  have hay : α i ≠ α x := fun hi => hix (α.injective hi)
  rw [removePair_apply_of_ne α hα x i hix hiy,
    clearPair_of_ne α z x i hix hiy, clearPair_of_ne α z x (α i) hax hay, hz]

 theorem clearPair_fixed (α : Equiv.Perm D) (z : D → H)
    (hα : ∀ i, α (α i) = i) (hz : ∀ i, α i = i → z i = 1)
    (x i : D) (hi : removePair α x i = i) : clearPair α z x i = 1 := by
  by_cases hix : i = x
  · subst i
    simp
  by_cases hiy : i = α x
  · subst i
    simp
  rw [removePair_apply_of_ne α hα x i hix hiy] at hi
  rw [clearPair_of_ne α z x i hix hiy, hz i hi]

/-- A maximal cut system has a face potential for arbitrary inverse pair labels.
No vertex equations are needed in this noncrossing case. -/
theorem exists_potential_of_maximal (α ρ : Equiv.Perm D) (z : D → H)
    (hα : ∀ i, α (α i) = i) (hz : ∀ i, z (α i) = (z i)⁻¹)
    (hfix : ∀ i, α i = i → z i = 1)
    (hmax : 2 * cycleCount (α * ρ) = 2 * cycleCount ρ + α.support.card) :
    ∃ u : D → H, (∀ i, u ((α * ρ) i) = u i) ∧
      ∀ i, u (α i) * z i = u i := by
  classical
  generalize he : α.support.card = e
  induction e using Nat.strong_induction_on generalizing α ρ z with
  | ind e ih =>
    by_cases hzero : α = 1
    · refine ⟨fun _ => 1, fun _ => rfl, fun i => ?_⟩
      simp [hfix i (by simp [hzero])]
    obtain ⟨x, hx⟩ : ∃ x, α x ≠ x := by
      by_contra hn
      apply hzero
      ext i
      simpa using not_exists_not.mp hn i
    let β := removePair α x
    let σ := Equiv.swap x (α x) * ρ
    let w := clearPair α z x
    have hβ : ∀ i, β (β i) = i := removePair_involutive α hα x
    have hf : β * σ = α * ρ := removePair_mul_swapped_rotation α ρ hα x
    have hs := removePair_support_card α hα x hx
    change β.support.card + 2 = α.support.card at hs
    have hsame : ρ.SameCycle x (α x) := sameCycle_pair_of_maximal α ρ hα hmax x
    have hc := Submission.Lib.PermutationPotentials.CycleSwaps.card_cycles_swap_mul_of_sameCycle
      ρ x (α x) (Ne.symm hx) hsame
    change cycleCount σ = cycleCount ρ + 1 at hc
    have hmax' : 2 * cycleCount (β * σ) = 2 * cycleCount σ + β.support.card := by
      rw [hf]
      omega
    have hlt : β.support.card < e := by omega
    obtain ⟨u, huf, hue⟩ := ih β.support.card hlt β σ w hβ
      (clearPair_inverse α z hα hz x) (clearPair_fixed α z hα hfix x) hmax' rfl
    have hnot : ¬ σ.SameCycle x (α x) :=
      Submission.Lib.PermutationPotentials.CycleSwaps.not_sameCycle_swap_mul_of_sameCycle
        ρ x (α x) (Ne.symm hx) hsame
    have hloops := sameCycle_pair_of_maximal β σ hβ hmax'
    let c : H := u x * (z x)⁻¹ * (u (α x))⁻¹
    let v : D → H := fun i => if σ.SameCycle i (α x) then c * u i else u i
    have hshift : ∀ {i j : D}, σ.SameCycle i j →
        (σ.SameCycle i (α x) ↔ σ.SameCycle j (α x)) := by
      intro i j hij
      exact ⟨fun hi => hij.symm.trans hi, fun hj => hij.trans hj⟩
    have hvx : v x = u x := by simp [v, hnot]
    have hvy : v (α x) = c * u (α x) := by
      dsimp only [v]
      rw [if_pos (Equiv.Perm.SameCycle.refl σ (α x))]
    refine ⟨v, ?_, ?_⟩
    · intro i
      have hstep : σ.SameCycle i ((β * σ) i) :=
        (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl σ i)).trans
          (hloops (σ i))
      have hp := hshift hstep
      rw [← hf]
      dsimp only [v]
      simp only [← hp, huf]
    · intro i
      by_cases hix : i = x
      · subst i
        rw [hvy, hvx]
        dsimp only [c]
        group
      by_cases hiy : i = α x
      · subst i
        rw [hα, hvx, hvy, hz]
        dsimp only [c]
        group
      have heq : β i = α i := removePair_apply_of_ne α hα x i hix hiy
      have hw : w i = z i := clearPair_of_ne α z x i hix hiy
      have hi := hue i
      rw [heq, hw] at hi
      have hp := hshift (heq ▸ hloops i)
      dsimp only [v]
      simp only [← hp]
      split_ifs <;> simp only [mul_assoc, hi]

end
end Submission.Obl.RankRibbonVertexPotential
