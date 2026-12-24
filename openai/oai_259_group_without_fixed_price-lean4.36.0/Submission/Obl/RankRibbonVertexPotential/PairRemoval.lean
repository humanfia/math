import Submission.Lib.PermutationPotentials.CycleSwaps

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.RankRibbonVertexPotential

noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev cycleCount (ρ : Equiv.Perm D) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ))

/-- Keep both darts, but unpair one edge. -/
def removePair (α : Equiv.Perm D) (x : D) : Equiv.Perm D :=
  Equiv.swap x (α x) * α

@[simp] theorem removePair_apply_self (α : Equiv.Perm D) (x : D) :
    removePair α x x = x := by
  simp [removePair, Equiv.Perm.mul_apply]

@[simp] theorem removePair_apply_pair (α : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) (x : D) :
    removePair α x (α x) = α x := by
  simp [removePair, Equiv.Perm.mul_apply, hα]

 theorem removePair_apply_of_ne (α : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) (x i : D) (hix : i ≠ x) (hiy : i ≠ α x) :
    removePair α x i = α i := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro hi
    have := congrArg α hi
    simp only [hα] at this
    exact hiy this
  · exact fun hi => hix (α.injective hi)

 theorem removePair_involutive (α : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) (x : D) :
    ∀ i, removePair α x (removePair α x i) = i := by
  intro i
  by_cases hix : i = x
  · subst i
    simp
  by_cases hiy : i = α x
  · subst i
    simp [removePair_apply_pair α hα]
  rw [removePair_apply_of_ne α hα x i hix hiy]
  rw [removePair_apply_of_ne α hα]
  · exact hα i
  · intro hi
    exact hiy (by simpa only [hα] using congrArg α hi)
  · exact fun hi => hix (α.injective hi)

 theorem removePair_support (α : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) (x : D) :
    (removePair α x).support = (α.support.erase x).erase (α x) := by
  ext i
  by_cases hix : i = x
  · subst i
    simp
  by_cases hiy : i = α x
  · subst i
    simp [removePair_apply_pair α hα]
  simp [Equiv.Perm.mem_support, Finset.mem_erase, hix, hiy,
    removePair_apply_of_ne α hα x i hix hiy]

 theorem removePair_support_card (α : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) (x : D) (hx : α x ≠ x) :
    (removePair α x).support.card + 2 = α.support.card := by
  have hxm : x ∈ α.support := Equiv.Perm.mem_support.mpr hx
  have hym : α x ∈ α.support.erase x := by
    simp [Finset.mem_erase, hx, Equiv.Perm.mem_support, hα, Ne.symm hx]
  rw [removePair_support α hα]
  have h1 := Finset.card_erase_add_one hxm
  have h2 := Finset.card_erase_add_one hym
  omega

 theorem removePair_mul_swapped_rotation (α ρ : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) (x : D) :
    removePair α x * (Equiv.swap x (α x) * ρ) = α * ρ := by
  have hs : α * Equiv.swap x (α x) = Equiv.swap x (α x) * α := by
    rw [Equiv.mul_swap_eq_swap_mul, hα]
    rw [Equiv.swap_comm (α x) x]
  rw [removePair, ← mul_assoc, mul_assoc (Equiv.swap x (α x)) α,
    hs, ← mul_assoc]
  simp

 theorem cycleCount_swap_mul_le (ρ : Equiv.Perm D) (x y : D) :
    cycleCount (Equiv.swap x y * ρ) ≤ cycleCount ρ + 1 := by
  by_cases hxy : x = y
  · have hs : Equiv.swap x y = (1 : Equiv.Perm D) := by subst y; ext; simp
    rw [hs, one_mul]
    omega
  by_cases hs : ρ.SameCycle x y
  · exact le_of_eq
      (Submission.Lib.PermutationPotentials.CycleSwaps.card_cycles_swap_mul_of_sameCycle
        ρ x y hxy hs)
  · have := Submission.Lib.PermutationPotentials.CycleSwaps.card_cycles_swap_mul_of_not_sameCycle
      ρ x y hs
    change cycleCount (Equiv.swap x y * ρ) + 1 = cycleCount ρ at this
    omega

/-- Every paired transposition increases the number of cycles by at most one. -/
theorem twice_cycleCount_mul_le (α ρ : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) :
    2 * cycleCount (α * ρ) ≤ 2 * cycleCount ρ + α.support.card := by
  generalize he : α.support.card = e
  induction e using Nat.strong_induction_on generalizing α ρ with
  | ind e ih =>
    by_cases hzero : α = 1
    · simp [hzero] at he ⊢
    obtain ⟨x, hx⟩ : ∃ x, α x ≠ x := by
      by_contra hn
      apply hzero
      ext x
      simpa using not_exists_not.mp hn x
    let β := removePair α x
    let σ := Equiv.swap x (α x) * ρ
    have hcard := removePair_support_card α hα x hx
    have hlt : β.support.card < e := by dsimp [β]; omega
    have hind := ih β.support.card hlt β σ (removePair_involutive α hα x) rfl
    have hf : β * σ = α * ρ := removePair_mul_swapped_rotation α ρ hα x
    rw [hf] at hind
    have hc := cycleCount_swap_mul_le ρ x (α x)
    change cycleCount σ ≤ cycleCount ρ + 1 at hc
    change β.support.card + 2 = α.support.card at hcard
    omega

/-- Joining two vertex cycles forces a deficit of two from the maximal face count. -/
theorem twice_cycleCount_mul_add_four_le (α ρ : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i) (x : D) (hxy : ¬ ρ.SameCycle x (α x)) :
    2 * cycleCount (α * ρ) + 4 ≤ 2 * cycleCount ρ + α.support.card := by
  have hx : α x ≠ x := by
    intro he
    apply hxy
    rw [he]
  have hi := twice_cycleCount_mul_le (removePair α x) (Equiv.swap x (α x) * ρ)
    (removePair_involutive α hα x)
  rw [removePair_mul_swapped_rotation α ρ hα] at hi
  have hc := Submission.Lib.PermutationPotentials.CycleSwaps.card_cycles_swap_mul_of_not_sameCycle
    ρ x (α x) hxy
  change cycleCount (Equiv.swap x (α x) * ρ) + 1 = cycleCount ρ at hc
  have hs := removePair_support_card α hα x hx
  omega

/-- At the maximal face count every paired edge stays within one vertex cycle. -/
theorem sameCycle_pair_of_maximal (α ρ : Equiv.Perm D)
    (hα : ∀ i, α (α i) = i)
    (hmax : 2 * cycleCount (α * ρ) = 2 * cycleCount ρ + α.support.card) :
    ∀ x, ρ.SameCycle x (α x) := by
  intro x
  by_contra hn
  have := twice_cycleCount_mul_add_four_le α ρ hα x hn
  omega

end
end Submission.Obl.RankRibbonVertexPotential
