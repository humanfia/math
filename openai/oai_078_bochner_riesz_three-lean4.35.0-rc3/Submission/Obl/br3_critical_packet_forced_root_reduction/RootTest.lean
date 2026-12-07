/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootTest.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootTest.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.CanonicalRoot

/-! Actual finite stochastic coefficient-root aperture tests. -/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

structure CoefficientRootTest (S : PacketSystem) where
  labels : ℕ
  law : Fin S.n → Fin labels → ℝ
  frame : Fin labels → E2 →ₗᵢ[ℝ] E2
  z : Fin labels → E2
  w : Fin labels → E2
  b : Fin labels → ℝ
  a : Fin labels → ℝ

namespace CoefficientRootTest

def Valid {S : PacketSystem} (T : CoefficientRootTest S) : Prop :=
  (∀ i j, 0 ≤ T.law i j) ∧ (∑ i, ∑ j, T.law i j) = 1 ∧
    (∀ j, 0 ≤ T.b j ∧ T.b j ≤ T.a j ∧ T.a j ≤ S.HP / 2) ∧
    ∀ i j, 0 < T.law i j → S.co i ≠ 0 ∧
      InRect (T.frame j) (T.z j) (S.ε ^ T.b j) (S.ε ^ T.a j) (S.V i) ∧
      InRect (T.frame j) (T.w j) (S.ε ^ T.b j) (S.ε ^ T.a j) (S.X i)

def Wide {S : PacketSystem} (T : CoefficientRootTest S) (α : ℝ) : Prop :=
  ∀ j, S.HP / 2 - α ≤ T.b j

noncomputable def score {S : PacketSystem} (T : CoefficientRootTest S) (γ : ℝ) : ℝ :=
  rootScoreNat T.law S.co γ S.ℓ T.b T.a / S.ℓ

theorem score_le {S : PacketSystem} {T : CoefficientRootTest S} (hT : T.Valid)
    {γ K : ℝ} (hell : 0 < S.ℓ) (hK : S.RootBoundedS γ K) : T.score γ ≤ K := by
  exact (div_le_iff₀ hell).mpr
    (hK.1 T.labels T.law T.frame T.z T.w T.b T.a hT.1 hT.2.1 hT.2.2.1 hT.2.2.2)

theorem coefficient_ne_zero_of_pos_row {S : PacketSystem} {T : CoefficientRootTest S}
    (hT : T.Valid) {i : Fin S.n} (hi : 0 < ∑ j, T.law i j) : S.co i ≠ 0 := by
  obtain ⟨j, hj, hpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun j _ => hT.1 i j)).mp hi
  exact (hT.2.2.2 i j hpos).1

noncomputable def singleton (S : PacketSystem) (i₀ : Fin S.n) : CoefficientRootTest S := by
  classical
  exact ⟨1, fun i _ => if i = i₀ then 1 else 0, fun _ => LinearIsometry.id,
    fun _ => S.V i₀, fun _ => S.X i₀, fun _ => S.HP / 2, fun _ => S.HP / 2⟩

theorem singleton_valid (S : PacketSystem) {i₀ : Fin S.n}
    (he : 0 < S.ε) (hHP : 0 ≤ S.HP) (hco : S.co i₀ ≠ 0) :
    (singleton S i₀).Valid := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [singleton]
    split_ifs <;> norm_num
  · change (∑ i : Fin S.n, ∑ _j : Fin 1, if i = i₀ then (1 : ℝ) else 0) = 1
    simp
  · intro j
    exact ⟨div_nonneg hHP (by norm_num), le_rfl, le_rfl⟩
  · intro i j hpos
    have hi : i = i₀ := by
      by_contra hi
      simpa [singleton, hi] using hpos
    subst i
    refine ⟨hco, ?_, ?_⟩ <;>
      simp [singleton, InRect, (Real.rpow_pos_of_pos he (S.HP / 2)).le]

theorem singleton_wide (S : PacketSystem) (i₀ : Fin S.n) {α : ℝ} (hα : 0 ≤ α) :
    (singleton S i₀).Wide α := by
  intro j
  change S.HP / 2 - α ≤ S.HP / 2
  linarith

end CoefficientRootTest

namespace PacketSystem

/-- A level strictly below the least coefficient certificate is exceeded
by the norm option or by an actual finite stochastic root test. -/
theorem norm_or_root_test {S : PacketSystem} {γ K : ℝ}
    (hell : 0 < S.ℓ) (hK : K < (PacketSystem.rootLevel S) γ) :
    K < ((3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2)) / S.ℓ ∨
      ∃ T : CoefficientRootTest S, T.Valid ∧ K < T.score γ := by
  classical
  by_contra h
  push_neg at h
  have hb : S.RootBoundedS γ K := by
    refine ⟨?_, (div_le_iff₀ hell).mp h.1⟩
    intro k q U z w b a hq hprob hshape hsupp
    let T : CoefficientRootTest S := ⟨k, q, U, z, w, b, a⟩
    have hT : T.Valid := ⟨hq, hprob, hshape, hsupp⟩
    exact (div_le_iff₀ hell).mp (h.2 T hT)
  exact (not_le_of_gt hK) (rootLevel_le hell hb)

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
