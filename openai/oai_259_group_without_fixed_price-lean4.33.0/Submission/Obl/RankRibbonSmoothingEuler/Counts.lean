import Submission.Lib.RibbonPermutation
import Submission.Obl.RankBigonMatching.Ports

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSmoothingEuler

open Equiv Submission.Lib.RibbonPermutation

variable {D V : Type*}

/-- The prescribed port lists identify precisely the cycles of the rotation. -/
theorem sameCycle_iff_label (ρ : Perm D) (q : D → V) (p : V → List D)
    (hp : ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
      (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v)
    (x y : D) : ρ.SameCycle x y ↔ q x = q y := by
  have hc (v : V) : Submission.Obl.RankBigonMatching.PortCycle ρ (p v) :=
    ⟨(hp v).1, (hp v).2.1, (hp v).2.2.1⟩
  have hq (i : D) : q (ρ i) = q i :=
    ((hp (q i)).2.2.2 (ρ i)).mp
      (((hc (q i)).mem_apply_iff i).mpr (((hp (q i)).2.2.2 i).mpr rfl))
  constructor
  · exact sameCycle_le_setoid ρ (Setoid.ker q) id (fun i => (hq i).symm)
  · intro h
    have hx : x ∈ p (q x) := ((hp (q x)).2.2.2 x).mpr rfl
    have hy : y ∈ p (q x) := ((hp (q x)).2.2.2 y).mpr h.symm
    obtain ⟨k, _, hk⟩ := (hc (q x)).exists_pow_eq hx hy
    exact ⟨(k : ℤ), by simpa only [zpow_natCast] using hk⟩

/-- Nonempty port lists make every vertex label occur. -/
theorem label_surjective (q : D → V) (p : V → List D)
    (hp : ∀ v, 0 < (p v).length ∧ ∀ i, i ∈ p v ↔ q i = v) :
    Function.Surjective q := by
  intro v
  have hm : (p v)[0]'(hp v).1 ∈ p v := List.getElem_mem _
  exact ⟨_, ((hp v).2 _).mp hm⟩

/-- Port labels count vertex cycles, including cycles of length one. -/
theorem card_cycles_of_ports (ρ : Perm D) (q : D → V) (p : V → List D)
    (hp : ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
      (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) :
    Nat.card (CycleClasses ρ) = Nat.card V := by
  let f : CycleClasses ρ → V :=
    Quotient.lift q (fun x y h => (sameCycle_iff_label ρ q p hp x y).mp h)
  have hi : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        intro h
        exact Quotient.sound ((sameCycle_iff_label ρ q p hp x y).mpr h)
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨i, hi⟩ := label_surjective q p (fun v => ⟨(hp v).2.1, (hp v).2.2.2⟩) v
    exact ⟨Quotient.mk _ i, hi⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)

/-- Once sphericity is known, the frozen numerical conclusion is immediate. -/
theorem euler_of_spherical {d K : ℕ} (ρ α : Perm (Fin d))
    (q : Fin d → Option (Fin K)) (p : Option (Fin K) → List (Fin d))
    (hp : ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
      (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v)
    (hα : Function.Involutive α) (hn : ∀ i, α i ≠ i) (hs : Spherical α ρ) :
    ∃ E : ℕ, d = 2 * E ∧ K + 1 + Nat.card (CycleClasses (α * ρ)) =
      E + 2 * Nat.card (Components α ρ) := by
  refine ⟨Nat.card (CycleClasses α), ?_, ?_⟩
  · simpa only [Fintype.card_fin] using card_eq_two_mul_cycles α hα hn
  · have hv : Nat.card (CycleClasses ρ) = K + 1 := by
      rw [card_cycles_of_ports ρ q p hp]
      simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    exact (spherical_iff_euler α ρ hα hn (K + 1) (Nat.card (CycleClasses α)) hv
      (card_eq_two_mul_cycles α hα hn)).mp hs

end Submission.Obl.RankRibbonSmoothingEuler
