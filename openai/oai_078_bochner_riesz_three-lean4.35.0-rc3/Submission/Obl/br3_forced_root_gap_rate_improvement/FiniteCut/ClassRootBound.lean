-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/ClassRootBound.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/ClassRootBound.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CapClasses
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Systems
import Submission.Lib.BR3PacketScore.RootLogSum
import Submission.Lib.BR3PacketScore.FrozenScore

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

theorem coefficient_energy_le_class_bin (S : PacketSystem) (cls : Finset (Fin S.n))
    {mk : ℝ} (hsupp : ∀ i, S.co i ≠ 0 → i ∈ cls)
    (hco : ∀ i ∈ cls, ‖S.co i‖ ^ 2 ≤ mk) :
    (∑ i, ‖S.co i‖ ^ 2) ≤ (cls.card : ℝ) * mk := by
  classical
  have heq : (∑ i, ‖S.co i‖ ^ 2) = ∑ i ∈ cls, ‖S.co i‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ cls)
    intro i _ hi
    have hz : S.co i = 0 := by by_contra h; exact hi (hsupp i h)
    simp [hz]
  rw [heq]
  exact (Finset.sum_le_sum hco).trans_eq (by simp)

/-- The actual cap cardinalities control every stochastic coefficient
query. The log-sum step is the ACCEPTED RootLogSum theorem. -/
theorem rootScoreNat_le_class_cap_counts (S : PacketSystem)
    (cls : Finset (Fin S.n)) (hne : cls.Nonempty) {γ g mk : ℝ} (hmk : 0 < mk)
    (hsupp : ∀ i, S.co i ≠ 0 → i ∈ cls) (hco : ∀ i ∈ cls, ‖S.co i‖ ^ 2 ≤ mk)
    (hcount : ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a : ℝ),
      0 ≤ b → b ≤ a → a ≤ (PacketSystem.HP S) / 2 →
      ((capAtoms S.V S.X cls U z w (S.ε ^ b) (S.ε ^ a)).card : ℝ) ≤
        Real.exp ((g - apWeight γ b a) * (PacketSystem.ℓ S)))
    {k : ℕ} (q : Fin S.n → Fin k → ℝ)
    (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2) (b a : Fin k → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ (PacketSystem.HP S) / 2)
    (hgeom : ∀ i j, 0 < q i j → S.co i ≠ 0 ∧
      InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (S.V i) ∧
      InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (S.X i)) :
    rootScoreNat q S.co γ (PacketSystem.ℓ S) b a ≤ Real.log cls.card +
      (3 / 2 : ℝ) * Real.log mk + (1 / 2 : ℝ) * g * (PacketSystem.ℓ S) := by
  classical
  have hNr : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  have hcap (j : Fin k) : (∑ i, if 0 < q i j then ‖S.co i‖ ^ 2 else 0) ≤
      mk * Real.exp ((g - apWeight γ (b j) (a j)) * (PacketSystem.ℓ S)) := by
    rw [← Finset.sum_filter]
    let A := capAtoms S.V S.X cls (U j) (z j) (w j) (S.ε ^ b j) (S.ε ^ a j)
    have hsub : Finset.univ.filter (fun i => 0 < q i j) ⊆ A := by
      intro i hi
      have hg := hgeom i j (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨hsupp i hg.1, hg.2⟩
    calc
      _ ≤ ∑ i ∈ A, ‖S.co i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ (A.card : ℝ) * mk := by
        exact (Finset.sum_le_sum (fun i hi => hco i (Finset.mem_filter.mp hi).1)).trans_eq
          (by simp [A, capAtoms])
      _ ≤ Real.exp ((g - apWeight γ (b j) (a j)) * (PacketSystem.ℓ S)) * mk :=
        mul_le_mul_of_nonneg_right
          (hcount (U j) (z j) (w j) (b j) (a j) (hshape j).1 (hshape j).2.1 (hshape j).2.2) hmk.le
      _ = _ := mul_comm _ _
  have h := packetScoreNat_le_mass_bounds q hq hprob (fun i => ‖S.co i‖ ^ 2)
    (fun i => sq_nonneg _) (fun i j hij => sq_pos_of_pos (norm_pos_iff.mpr (hgeom i j hij).1))
    (fun j => apWeight γ (b j) (a j)) (PacketSystem.ℓ S) (coefficient_energy_le_class_bin S cls hsupp hco)
    (fun j => mk * Real.exp ((g - apWeight γ (b j) (a j)) * (PacketSystem.ℓ S))) hcap
  have hlog (j : Fin k) :
      Real.log (mk * Real.exp ((g - apWeight γ (b j) (a j)) * (PacketSystem.ℓ S))) +
        (PacketSystem.ℓ S) * apWeight γ (b j) (a j) = Real.log mk + g * (PacketSystem.ℓ S) := by
    rw [Real.log_mul hmk.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hsum : (∑ j, colMass q j) = 1 := by
    unfold colMass
    rw [Finset.sum_comm]
    exact hprob
  simp_rw [hlog] at h
  rw [← Finset.sum_mul, hsum, one_mul, Real.log_mul hNr.ne' hmk.ne',
    packetScoreNat_eq_frozen q hq] at h
  change rootScoreNat q S.co γ (PacketSystem.ℓ S) b a ≤ _ at h
  linarith only [h]

/-- A bounded geometric class has a coefficient-root certificate,
including the norm option. The latter follows by covering the bounded
root region with unit caps, rather than dropping the norm option. -/
theorem PacketSystem.rootBoundedS_of_class_cap_counts (S : PacketSystem)
    (cls : Finset (Fin S.n)) (hne : cls.Nonempty) {γ g mk D : ℝ}
    (hell : 0 < (PacketSystem.ℓ S)) (hHP : 0 ≤ (PacketSystem.HP S)) (hmk : 0 < mk) (hD : 1 ≤ D)
    (henergy : 0 < ∑ i, ‖S.co i‖ ^ 2)
    (hsupp : ∀ i, S.co i ≠ 0 → i ∈ cls) (hco : ∀ i ∈ cls, ‖S.co i‖ ^ 2 ≤ mk)
    (hcoords : ∀ i ∈ cls, ‖S.V i‖ ≤ D ∧ ‖S.X i‖ ≤ D)
    (hcount : ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a : ℝ),
      0 ≤ b → b ≤ a → a ≤ (PacketSystem.HP S) / 2 →
      ((capAtoms S.V S.X cls U z w (S.ε ^ b) (S.ε ^ a)).card : ℝ) ≤
        Real.exp ((g - apWeight γ b a) * (PacketSystem.ℓ S))) :
    (PacketSystem.RootBoundedS S) γ ((Real.log cls.card + (3 / 2 : ℝ) * Real.log mk +
      (1 / 2 : ℝ) * g * (PacketSystem.ℓ S) + (1 / 2 : ℝ) * Real.log ((⌈D⌉₊ : ℝ) ^ 4)) / (PacketSystem.ℓ S)) := by
  classical
  have hNr : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  have hceil : (1 : ℝ) ≤ (⌈D⌉₊ : ℝ) := hD.trans (Nat.le_ceil D)
  have hC : (1 : ℝ) ≤ (⌈D⌉₊ : ℝ) ^ 4 := one_le_pow₀ hceil
  have hCpos := zero_lt_one.trans_le hC
  have heq : capAtoms S.V S.X cls LinearIsometry.id 0 0 D D = cls := by
    ext i
    simp only [capAtoms, Finset.mem_filter]
    constructor
    · exact And.left
    · intro hi
      refine ⟨hi, ?_, ?_⟩
      · constructor <;> simpa [InRect, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (S.V i) _).trans (hcoords i hi).1
      · constructor <;> simpa [InRect, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (S.X i) _).trans (hcoords i hi).2
  have hcard : (cls.card : ℝ) ≤ (⌈D⌉₊ : ℝ) ^ 4 * Real.exp (g * (PacketSystem.ℓ S)) := by
    have h := card_capAtoms_enlarged_le S.V S.X cls hD (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1) LinearIsometry.id 0 0 (fun z w => by
        simpa [apWeight] using hcount LinearIsometry.id z w 0 0 le_rfl le_rfl (by linarith))
    simpa only [mul_one, heq] using h
  have hlogcard := Real.log_le_log hNr hcard
  rw [Real.log_mul hCpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlogcard
  have hnorm := Real.log_le_log henergy (coefficient_energy_le_class_bin S cls hsupp hco)
  rw [Real.log_mul hNr.ne' hmk.ne'] at hnorm
  have hK : ((Real.log cls.card + (3 / 2 : ℝ) * Real.log mk +
      (1 / 2 : ℝ) * g * (PacketSystem.ℓ S) + (1 / 2 : ℝ) * Real.log ((⌈D⌉₊ : ℝ) ^ 4)) / (PacketSystem.ℓ S)) * (PacketSystem.ℓ S) =
      Real.log cls.card + (3 / 2 : ℝ) * Real.log mk +
        (1 / 2 : ℝ) * g * (PacketSystem.ℓ S) + (1 / 2 : ℝ) * Real.log ((⌈D⌉₊ : ℝ) ^ 4) :=
    div_mul_cancel₀ _ hell.ne'
  constructor
  · intro k q U z w b a hq hprob hshape hgeom
    rw [hK]
    have h := rootScoreNat_le_class_cap_counts S cls hne hmk hsupp hco hcount
      q U z w b a hq hprob hshape hgeom
    linarith [Real.log_nonneg hC]
  · rw [hK]
    linarith only [hnorm, hlogcard]

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
