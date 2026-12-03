-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentMarginals.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Lib.BR3ApertureCoherence.FiniteConditioning
import Submission.Lib.BR3RootSupremum.Mixtures

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

variable {Ω G Z : Type*} [Fintype Ω] [Fintype G] [Fintype Z]

/-- Geometric and conditional auxiliary marginals of the literal current
sample law, including normalized completions at zero geometric mass. -/
structure CurrentJointMarginals (p : Ω → ℝ) (geo : Ω → G) (aux : G → Ω → Z) where
  μ : G → ℝ
  α : G → Z → ℝ
  μ_nonneg : ∀ g, 0 ≤ μ g
  μ_total : (∑ g, μ g) = 1
  α_nonneg : ∀ g z, 0 ≤ α g z
  α_total : ∀ g, (∑ z, α g z) = 1
  joint : ∀ g z, fiberMass p (fun ω => (geo ω, aux (geo ω) ω)) (g, z) = μ g * α g z

/-- The accepted normalized partition construction gives the actual
conditional winner marginal; its product with the geometric marginal is
exactly the original joint current law. -/
theorem exists_current_joint_marginals (p : Ω → ℝ) (geo : Ω → G) (aux : G → Ω → Z)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1) :
    Nonempty (CurrentJointMarginals p geo aux) := by
  classical
  obtain ⟨q, hq, hqsum, hjoint⟩ :=
    Submission.Lib.BR3ApertureCoherence.exists_normalized_partition_laws p geo hp hprob
  let μ := fiberMass p geo
  let α := fun g => fiberMass (q g) (aux g)
  have hμ (g) : 0 ≤ μ g := Submission.Lib.BR3Transport.fiberMass_nonneg p geo hp g
  have hμsum : (∑ g, μ g) = 1 := by
    simpa only [mul_one, hprob] using fiber_sum_mul p geo (fun _ => (1 : ℝ))
  have hα (g z) : 0 ≤ α g z :=
    Submission.Lib.BR3Transport.fiberMass_nonneg (q g) (aux g) (hq g) z
  have hαsum (g) : (∑ z, α g z) = 1 := by
    simpa only [mul_one, hqsum] using fiber_sum_mul (q g) (aux g) (fun _ => (1 : ℝ))
  refine ⟨⟨μ, α, hμ, hμsum, hα, hαsum, ?_⟩⟩
  intro g z
  dsimp only [α, fiberMass]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hj := hjoint ω g
  by_cases hg : geo ω = g
  · rw [if_pos hg] at hj
    simp only [hg, Prod.mk.injEq, true_and]
    by_cases hz : aux g ω = z
    · simpa only [if_pos hz] using hj
    · simp only [if_neg hz, mul_zero]
  · rw [if_neg hg] at hj
    have hpair : (geo ω, aux (geo ω) ω) ≠ (g, z) :=
      fun h => hg (congrArg Prod.fst h)
    rw [if_neg hpair]
    by_cases hz : aux g ω = z
    · simpa only [if_pos hz] using hj
    · simp only [if_neg hz, mul_zero]

namespace CurrentJointMarginals

variable {p : Ω → ℝ} {geo : Ω → G} {aux : G → Ω → Z}
  (M : CurrentJointMarginals p geo aux)

theorem expectation (f : G × Z → ℝ) :
    (∑ g, M.μ g * (∑ z, M.α g z * f (g, z))) =
      ∑ j, fiberMass p (fun ω => (geo ω, aux (geo ω) ω)) j * f j := by
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, M.joint, mul_assoc]

/-- Entropy is that of the CURRENT joint marginal. It retains the whole
geometric entropy even when the number of geometric cells grows. -/
theorem entropy [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1) :
    entropy (tableMeasure p) (fun ω => (geo ω, aux (geo ω) ω)) =
      (∑ g, Real.negMulLog (M.μ g)) +
        ∑ g, M.μ g * (∑ z, Real.negMulLog (M.α g z)) := by
  rw [Submission.Lib.BR3ApertureCoherence.entropy_table_eq_massEntropy p hp hprob]
  have heq : fiberMass p (fun ω => (geo ω, aux (geo ω) ω)) =
      fun j : G × Z => M.μ j.1 * M.α j.1 j.2 := by
    funext j
    exact M.joint j.1 j.2
  rw [heq, Submission.Lib.BR3RootSupremum.massEntropy_join M.μ M.α M.α_total]
  rfl

theorem positive_joint {g : G} {z : Z} (hg : M.μ g ≠ 0) (hz : M.α g z ≠ 0) :
    0 < fiberMass p (fun ω => (geo ω, aux (geo ω) ω)) (g, z) := by
  rw [M.joint]
  exact mul_pos (lt_of_le_of_ne (M.μ_nonneg g) hg.symm)
    (lt_of_le_of_ne (M.α_nonneg g z) hz.symm)

end CurrentJointMarginals

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
