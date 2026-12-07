/-
Adapted from: lean-pool:Chudnovsky
The q-expansion leading-term comparison in Asymptotics.lean adapts the polynomial
limit in LeanPool.Chudnovsky, SingularModuli/Kronecker.lean.
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Lib.PrimeModularDiscriminant.Asymptotics
namespace Submission.Lib.PrimeModularDiscriminant
open UpperHalfPlane Filter Topology Polynomial Submission.Lib.PrimeModularPolynomial
noncomputable section
private theorem tendsto_zero_of_lt_pole {k l : ℕ} {g : ℍ → ℂ} {a : ℝ} (hkl : k < l)
    (hg : Tendsto (fun τ => ‖g τ * q τ ^ k‖) atImInfty (𝓝 a)) :
    Tendsto (fun τ => ‖g τ * q τ ^ l‖) atImInfty (𝓝 0) := by
  have hq := (q_tendsto_zero.pow (l-k)).norm
  rw [zero_pow (Nat.sub_ne_zero_of_lt hkl), norm_zero] at hq
  have h := hg.mul hq
  rw [mul_zero] at h
  exact h.congr fun τ => by
    rw [← norm_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hkl.le]
/-- Degree and absolute value of the leading coefficient of
Resₓ(Φₚ(Y,X), ∂ₓΦₚ(Y,X)). -/
theorem orbitResultant_degree_leading (p : ℕ) [Fact p.Prime] :
    (orbitResultant p).natDegree = 2*p^2+(p-1) ∧
      (orbitResultant p).leadingCoeff.natAbs = p^p := by
  let G := orbitResultant p
  let d := 2*p^2+(p-1)
  let g (τ : ℍ) := G.eval₂ (Int.castRingHom ℂ) (j τ)
  have hA : Tendsto (fun τ => ‖g τ * q τ ^ d‖) atImInfty (𝓝 ((p:ℝ)^p)) := norm_resultant_limit p
  have hB := (eval2_qpow_tendsto G).norm
  have hp : (p : ℝ)^p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hG : G ≠ 0 := by
    intro hz
    have h₀ : Tendsto (fun τ => ‖g τ * q τ ^ d‖) atImInfty (𝓝 0) := by simp [g, hz]
    exact hp (tendsto_nhds_unique hA h₀)
  have hd : G.natDegree = d := by
    rcases lt_trichotomy G.natDegree d with h | h | h
    · exact (hp (tendsto_nhds_unique hA (tendsto_zero_of_lt_pole h hB))).elim
    · exact h
    · have h₀ := tendsto_nhds_unique hB (tendsto_zero_of_lt_pole h hA)
      have hl : G.leadingCoeff = 0 := by exact_mod_cast norm_eq_zero.mp h₀
      exact (hG (leadingCoeff_eq_zero.mp hl)).elim
  refine ⟨hd, ?_⟩
  rw [hd] at hB
  have hl := tendsto_nhds_unique hB hA
  rw [Complex.norm_intCast, ← Int.cast_abs] at hl
  have hInt : |G.leadingCoeff| = (p ^ p : ℕ) := by exact_mod_cast hl
  simpa only [Int.natAbs_abs, Int.natAbs_natCast] using congrArg Int.natAbs hInt
end
end Submission.Lib.PrimeModularDiscriminant
