import Submission.Obl.RankRibbonComponentFactorization.Components

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

noncomputable section

open Submission.Lib.PermutationPotentials

variable {D : Type*} [DecidableEq D]

/-- Away from its endpoints the removed pairing edge does not change the pairing. -/
theorem cut_pair_apply (α : Equiv.Perm D) (hinv : ∀ i, α (α i) = i)
    (x t : D) (hx : t ≠ x) (hy : t ≠ α x) : cut α x (α x) t = α t := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact hy ((hinv t).symm.trans (congrArg α h))
  · exact fun h => hx (α.injective h)

theorem cut_pair_involutive (α : Equiv.Perm D) (hinv : ∀ i, α (α i) = i) (x : D) :
    ∀ i, cut α x (α x) (cut α x (α x) i) = i := by
  intro t
  by_cases hx : t = x
  · subst t; simp [cut, Equiv.Perm.mul_apply]
  by_cases hy : t = α x
  · subst t; simp [cut, Equiv.Perm.mul_apply, hinv]
  rw [cut_pair_apply α hinv x t hx hy,
    cut_pair_apply α hinv x (α t) (fun h => hy ((hinv t).symm.trans (congrArg α h)))
      (fun h => hx (α.injective h)), hinv]

theorem cut_pair_face (α ρ : Equiv.Perm D) (hinv : ∀ i, α (α i) = i) (x : D) :
    cut α x (α x) * cut ρ x (α x) = α * ρ := by
  ext t
  change Equiv.swap x (α x) (α (Equiv.swap x (α x) (ρ t))) = α (ρ t)
  by_cases hx : ρ t = x
  · simp [hx, hinv]
  by_cases hy : ρ t = α x
  · simp [hy, hinv]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  exact cut_pair_apply α hinv x (ρ t) hx hy

variable [Fintype D]

theorem card_support_cut_pair (α : Equiv.Perm D) (hinv : ∀ i, α (α i) = i)
    (x : D) (hne : α x ≠ x) :
    (cut α x (α x)).support.card + 2 = α.support.card := by
  have hs : (cut α x (α x)).support = α.support \ {x, α x} := by
    ext t
    by_cases hx : t = x
    · subst t; simp [cut, Equiv.Perm.mem_support, Equiv.Perm.mul_apply]
    by_cases hy : t = α x
    · subst t; simp [cut, Equiv.Perm.mem_support, Equiv.Perm.mul_apply, hinv]
    simp [Equiv.Perm.mem_support, cut_pair_apply α hinv x t hx hy, hx, hy]
  have hsub : {x, α x} ⊆ α.support := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Equiv.Perm.mem_support.mpr hne
    · simpa only [Equiv.Perm.mem_support, hinv] using hne.symm
  rw [hs, Finset.card_sdiff_of_subset hsub]
  have hc : ({x, α x} : Finset D).card = 2 := by simp [hne.symm]
  have hle := Finset.card_le_card hsub
  omega

theorem card_components_one (ρ : Equiv.Perm D) :
    Nat.card (Components 1 ρ) = Nat.card (Cycles ρ) := by
  apply Nat.card_congr
  apply Quotient.congrRight
  intro a b
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    | refl a => exact Equiv.Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · exact connected_of_sameCycle 1 ρ

/-- The combinatorial Euler inequality, allowing inert fixed pairing darts. -/
theorem euler_le (E : ℕ) (α ρ : Equiv.Perm D)
    (hinv : ∀ i, α (α i) = i) (hcard : α.support.card = 2 * E) :
    Nat.card (Cycles ρ) + Nat.card (Cycles (α * ρ)) ≤ E + 2 * Nat.card (Components α ρ) := by
  induction E generalizing α ρ with
  | zero =>
    have he : α = 1 := Equiv.Perm.card_support_eq_zero.mp (by simpa using hcard)
    subst α
    simp only [one_mul, card_components_one]
    omega
  | succ E ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < α.support.card by omega)
    have hne : α x ≠ x := Equiv.Perm.mem_support.mp hx
    have hc := card_support_cut_pair α hinv x hne
    have hsmall : (cut α x (α x)).support.card = 2 * E := by omega
    have hbound := ih (cut α x (α x)) (cut ρ x (α x))
      (cut_pair_involutive α hinv x) hsmall
    rw [cut_pair_face α ρ hinv x] at hbound
    have hconn := connected_alpha α ρ x
    by_cases hs : ρ.SameCycle x (α x)
    · have hv := CycleSwaps.card_cycles_swap_mul_of_sameCycle ρ x (α x) hne.symm hs
      have hcle := card_components_cut_le α ρ x (α x) hconn
      change Nat.card (Cycles (cut ρ x (α x))) = Nat.card (Cycles ρ) + 1 at hv
      omega
    · have hv := CycleSwaps.card_cycles_swap_mul_of_not_sameCycle ρ x (α x) hs
      have hjoin := CycleSwaps.sameCycle_swap_mul_of_not_sameCycle ρ x (α x) hs
      have he := connected_cut_eq α ρ x (α x) hconn
        (connected_of_sameCycle (cut α x (α x)) (cut ρ x (α x)) hjoin)
      have hc' : Nat.card (Components (cut α x (α x)) (cut ρ x (α x))) =
          Nat.card (Components α ρ) := by
        apply Nat.card_congr
        exact Quotient.congrRight fun a b => (congrFun (congrFun he a) b).to_iff
      change Nat.card (Cycles (cut ρ x (α x))) + 1 = Nat.card (Cycles ρ) at hv
      omega

def Spherical (α ρ : Equiv.Perm D) (E : ℕ) : Prop :=
  Nat.card (Cycles ρ) + Nat.card (Cycles (α * ρ)) = E + 2 * Nat.card (Components α ρ)

theorem spherical_cut_join (E : ℕ) (α ρ : Equiv.Perm D)
    (hinv : ∀ i, α (α i) = i) (hsph : Spherical α ρ (E + 1))
    (x : D) (hs : ¬ ρ.SameCycle x (α x)) :
    Spherical (cut α x (α x)) (cut ρ x (α x)) E := by
  have hv := CycleSwaps.card_cycles_swap_mul_of_not_sameCycle ρ x (α x) hs
  have hjoin := CycleSwaps.sameCycle_swap_mul_of_not_sameCycle ρ x (α x) hs
  have he := connected_cut_eq α ρ x (α x) (connected_alpha α ρ x)
    (connected_of_sameCycle (cut α x (α x)) (cut ρ x (α x)) hjoin)
  have hc : Nat.card (Components (cut α x (α x)) (cut ρ x (α x))) =
      Nat.card (Components α ρ) := by
    apply Nat.card_congr
    exact Quotient.congrRight fun a b => (congrFun (congrFun he a) b).to_iff
  change Nat.card (Cycles (cut ρ x (α x))) + 1 = Nat.card (Cycles ρ) at hv
  unfold Spherical at *
  rw [cut_pair_face α ρ hinv x, hc]
  omega

/-- In a sphere a loop splits the component into two. -/
theorem spherical_cut_split (E : ℕ) (α ρ : Equiv.Perm D)
    (hinv : ∀ i, α (α i) = i) (hcard : α.support.card = 2 * (E + 1))
    (hsph : Spherical α ρ (E + 1)) (x : D) (hne : α x ≠ x)
    (hs : ρ.SameCycle x (α x)) :
    Spherical (cut α x (α x)) (cut ρ x (α x)) E ∧
      ¬ Connected (cut α x (α x)) (cut ρ x (α x)) x (α x) := by
  have hsupport := card_support_cut_pair α hinv x hne
  have hc : (cut α x (α x)).support.card = 2 * E := by omega
  have hi := euler_le E (cut α x (α x)) (cut ρ x (α x))
    (cut_pair_involutive α hinv x) hc
  rw [cut_pair_face α ρ hinv x] at hi
  have hv := CycleSwaps.card_cycles_swap_mul_of_sameCycle ρ x (α x) hne.symm hs
  change Nat.card (Cycles (cut ρ x (α x))) = Nat.card (Cycles ρ) + 1 at hv
  have hconn := connected_alpha α ρ x
  have hle := card_components_cut_le α ρ x (α x) hconn
  have hsph' := hsph
  unfold Spherical at hsph'
  have hsep : ¬ Connected (cut α x (α x)) (cut ρ x (α x)) x (α x) := by
    intro hnew
    have he := connected_cut_eq α ρ x (α x) hconn hnew
    have hec : Nat.card (Components (cut α x (α x)) (cut ρ x (α x))) =
        Nat.card (Components α ρ) := by
      apply Nat.card_congr
      exact Quotient.congrRight fun a b => (congrFun (congrFun he a) b).to_iff
    omega
  refine ⟨?_, hsep⟩
  unfold Spherical
  rw [cut_pair_face α ρ hinv x]
  omega

end
end Submission.Obl.RankRibbonComponentFactorization
