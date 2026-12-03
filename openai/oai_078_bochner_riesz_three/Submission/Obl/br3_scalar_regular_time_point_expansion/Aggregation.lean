import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_scalar_regular_time_point_expansion

open Finset
open Submission.Lib.BR3Transport

/-- Summing the particle masses over a point bin gives its column marginal. -/
theorem point_mass_marginal {n m : ℕ} {X : Type*} [DecidableEq X]
    (p : Fin n → Fin m → ℝ) (ν : Fin m → ℝ) (P : Fin m → X)
    (hν : ∀ j, ν j = ∑ i, p i j) (z : X) :
    (∑ i, fiberMass (p i) P z) = fiberMass ν P z := by
  simp only [fiberMass]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  split_ifs <;> simp [hν]

/-- Point bins outside the positive column support have zero mass. -/
theorem sum_point_mass_support {m : ℕ} {X : Type*} [DecidableEq X]
    (ν : Fin m → ℝ) (P : Fin m → X) (hν : ∀ j, 0 ≤ ν j) :
    (∑ z ∈ (univ.filter (fun j => 0 < ν j)).image P, fiberMass ν P z) = ∑ j, ν j := by
  let S := (univ.filter (fun j => 0 < ν j)).image P
  have heq : (∑ z ∈ S, fiberMass ν P z) = ∑ j ∈ univ.filter (fun j => P j ∈ S), ν j := by
    simpa only [fiberMass, sum_filter] using
      sum_fiberwise_eq_sum_filter (univ : Finset (Fin m)) S P ν
  rw [heq]
  apply sum_subset (filter_subset _ _)
  intro j hj hjS
  have hn : ¬0 < ν j := by
    intro hp
    apply hjS
    exact mem_filter.mpr ⟨hj, mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hp⟩, rfl⟩⟩
  exact le_antisymm (not_lt.mp hn) (hν j)

/-- Positive point-bin mass has a positive original column witnessing it. -/
theorem point_mass_witness {n m : ℕ} {X : Type*} [DecidableEq X]
    (p : Fin n → Fin m → ℝ) (P : Fin m → X) (hp : ∀ i j, 0 ≤ p i j)
    (i : Fin n) (z : X) (hz : 0 < fiberMass (p i) P z) :
    ∃ j, P j = z ∧ 0 < p i j := by
  by_contra! hn
  have heq : fiberMass (p i) P z = 0 := by
    apply sum_eq_zero
    intro j hj
    split_ifs with hjz
    · exact le_antisymm (hn j hjz) (hp i j)
    · rfl
  linarith

/-- A time-bin atom bound also bounds each time--position bin. -/
theorem point_mass_le_time_atom {n m : ℕ}
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (c x : Fin m → ℝ)
    (P : Fin m → ℤ × ℤ) {ρ b : ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (hμ : ∀ i, 0 ≤ μ i) (hb : 0 ≤ b)
    (hP : ∀ j, P j = (⌊c j / ρ⌋, ⌊x j / ρ⌋))
    (htime : ∀ i j, (∑ k, if (⌊c k / ρ⌋ : ℤ) = ⌊c j / ρ⌋ then p i k else 0) ≤ b * μ i)
    (i : Fin n) (z : ℤ × ℤ) : fiberMass (p i) P z ≤ b * μ i := by
  classical
  by_cases hz : z ∈ univ.image P
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    calc
      fiberMass (p i) P (P j) ≤
          ∑ k, if (⌊c k / ρ⌋ : ℤ) = ⌊c j / ρ⌋ then p i k else 0 := by
        apply sum_le_sum
        intro k hk
        by_cases hkj : P k = P j
        · have ht : (⌊c k / ρ⌋ : ℤ) = ⌊c j / ρ⌋ := by
            simpa only [hP, Prod.mk.injEq] using congrArg Prod.fst hkj
          simp only [hkj, ht, ite_true]
          exact le_rfl
        · simp only [hkj, ite_false]
          split_ifs
          · exact hp i k
          · exact le_rfl
      _ ≤ b * μ i := htime i j
  · have hzero : fiberMass (p i) P z = 0 := by
      apply sum_eq_zero
      intro j hj
      have hjz : P j ≠ z := by
        intro heq
        exact hz (mem_image.mpr ⟨j, hj, heq⟩)
      simp [hjz]
    rw [hzero]
    exact mul_nonneg hb (hμ i)

end Submission.Obl.br3_scalar_regular_time_point_expansion
