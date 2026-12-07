/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/ParentProductCore.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.ParentProductFloors
import Submission.Lib.BR3OriginalMiddle.SimultaneousTupleCores

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

universe u

/-- One point-only core restores all named tuple products and also
controls the ratio of the final marginals to their joint parent mass.
The latter costs just one extra floor observation. It holds on EVERY
positive retained parent, so no later parent filter can damage the
restored coordinate products. -/
theorem exists_simultaneous_tuple_core_with_parent_ratio
    {Ω ι : Type*} {S T B : Type u} [Fintype Ω] [Fintype ι]
    [DecidableEq S] [DecidableEq T] [DecidableEq B] {k : ℕ} (hk : 0 < k)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (H : Finset Ω) (G : ι → Fin k → Ω → S) (w : ι → Fin k → S → ℝ)
    (hw : ∀ i j a, 0 ≤ w i j a)
    (hw1 : ∀ i j (C : Finset S), ∑ a ∈ C, w i j a ≤ 1)
    (K : ι → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hcomp : ∀ i ω, ω ∈ H → 0 < p ω →
      fiberIn p univ (fun ω => fun j => G i j ω) (fun j => G i j ω) ≤
        K i * ∏ j, w i j (G i j ω))
    (X : Ω → T) (N : Ω → B) {δ : ℝ} (hδ : 0 < δ)
    (hbudget : 1 / 2 ≤ setMass p H - δ * (Fintype.card ι * k + 1)) :
    ∃ E : Finset Ω, E ⊆ H ∧ 1 / 2 ≤ setMass p E ∧
      (∀ ω, finiteCoreNormalizedLaw p E ω ≤ 2 * p ω) ∧
      (∀ i a, fiberIn (finiteCoreNormalizedLaw p E) univ (fun ω => fun j => G i j ω) a ≤
        (K i / δ ^ k) * ∏ j, fiberIn (finiteCoreNormalizedLaw p E) univ (G i j) (a j)) ∧
      (∀ a b, 0 < fiberIn p E (fun ω => (X ω, N ω)) (a, b) →
        fiberIn (finiteCoreNormalizedLaw p E) univ X a *
            fiberIn (finiteCoreNormalizedLaw p E) univ N b ≤
          (2 / δ) * fiberIn (finiteCoreNormalizedLaw p E) univ (fun ω => (X ω, N ω)) (a, b)) := by
  let F : Unit → Ω → T × B := fun _ ω => (X ω, N ω)
  let v : Unit → (T × B) → ℝ := fun _ a => fiberIn p univ X a.1 * fiberIn p univ N a.2
  have hv : ∀ i a, 0 ≤ v i a := fun _ _ =>
    mul_nonneg (fiberIn_nonneg hp _ _ _) (fiberIn_nonneg hp _ _ _)
  have hv1 : ∀ i (C : Finset (T × B)), ∑ a ∈ C, v i a ≤ 1 :=
    fun _ C => finite_marginal_product_sum_le_one p hp hp1 X N C
  obtain ⟨E, hEH, hmass, hprod, _, hF⟩ := exists_simultaneous_tuple_core
    p hp univ H (subset_univ H) G w hw hw1 F v hv hv1 K hK hδ hcomp
  have hMhalf : 1 / 2 ≤ setMass p E := hbudget.trans (by simpa only [Fintype.card_unit, Nat.cast_one] using hmass)
  have hM : 0 < setMass p E := lt_of_lt_of_le (by norm_num) hMhalf
  have hM1 : setMass p E ≤ 1 := by
    calc
      _ ≤ ∑ ω, p ω := sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun ω _ _ => hp ω)
      _ = 1 := hp1
  refine ⟨E, hEH, hMhalf, ?_, ?_, ?_⟩
  · intro ω
    have hinv : (setMass p E)⁻¹ ≤ 2 :=
      (inv_le_iff_one_le_mul₀' hM).mpr (by linarith only [hMhalf])
    exact (finiteCoreNormalizedLaw_domination p hp E hM ω).trans
      (mul_le_mul_of_nonneg_right hinv (hp ω))
  · intro i a
    exact finiteCoreNormalizedLaw_tuple_product_le hk p hp E hM hM1 (G i)
      (div_nonneg (hK i) (pow_nonneg hδ.le _)) (hprod i) a
  · intro a b hparent
    apply finiteCoreNormalizedLaw_parent_product_ratio_half p hp E hMhalf X N hδ _ a b hparent
    exact fun a b => hF () (a, b)

end Submission.Lib.BR3OriginalMiddle
