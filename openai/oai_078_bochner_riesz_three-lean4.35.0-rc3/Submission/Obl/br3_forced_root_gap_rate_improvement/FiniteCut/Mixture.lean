-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/Mixture.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/Mixture.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Lib.BR3PacketScore.ScoreSplit
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Systems
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Growth
import Submission.Lib.BR3PacketScore.FrozenScore

/-! Mixtures of actual test laws. The localizer is determined by the row
and aperture on positive support, so its entropy is kept exactly. Zero
localizer masses impose no condition on a normalized conditional law. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

def mixtureTable {I O A : Type*} [Fintype I]
    (μ : I → ℝ) (p : I → O → A → ℝ) (o : O) (a : A) : ℝ :=
  ∑ j, μ j * p j o a

/-- Exact gluing of the local scores, retaining the entropy of the
geometric localizer rather than charging its cardinality. -/
theorem packetScoreNat_mixture
    {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
    (μ : I → ℝ) (p : I → O → A → ℝ) (rowTag : O → I) (colTag : A → I)
    (hμ : ∀ j, 0 ≤ μ j) (hp : ∀ j o a, 0 ≤ p j o a)
    (hprob : ∀ j, μ j ≠ 0 → (∑ o, ∑ a, p j o a) = 1)
    (hsupp : ∀ j o a, p j o a ≠ 0 → rowTag o = j ∧ colTag a = j)
    (m : O → ℝ) (w : A → ℝ) (ℓ : ℝ) :
    packetScoreNat (mixtureTable μ p) m w ℓ =
      (∑ j, Real.negMulLog (μ j)) +
        ∑ j, μ j * packetScoreNat (p j) m w ℓ := by
  classical
  let q := mixtureTable μ p
  have hout (j : I) (o : O) (a : A) (h : rowTag o ≠ j) : p j o a = 0 := by
    by_contra hzero
    exact h (hsupp j o a hzero).1
  have hqpoint (o : O) (a : A) : q o a = μ (rowTag o) * p (rowTag o) o a := by
    unfold q mixtureTable
    apply Finset.sum_eq_single (rowTag o)
    · intro j _ hj
      rw [hout j o a (Ne.symm hj), mul_zero]
    · simp
  have hq (o : O) (a : A) : 0 ≤ q o a :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hμ j) (hp j o a))
  have hsupport (o : O) (a : A) (h : q o a ≠ 0) : rowTag o = colTag a := by
    have hprod : μ (rowTag o) * p (rowTag o) o a ≠ 0 := hqpoint o a ▸ h
    exact (hsupp (rowTag o) o a (mul_ne_zero_iff.mp hprod).2).2.symm
  have hmass (j : I) : labelMass q rowTag j = μ j := by
    have hterm (o : O) (a : A) :
        (if rowTag o = j then q o a else 0) = μ j * p j o a := by
      by_cases ho : rowTag o = j
      · rw [if_pos ho, hqpoint, ho]
      · rw [if_neg ho, hout j o a ho, mul_zero]
    unfold labelMass
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hj : μ j = 0
    · simp only [hj, zero_mul]
    · rw [hprob j hj, mul_one]
  have hcond (j : I) (hj : μ j ≠ 0) : condTable q rowTag j = p j := by
    funext o a
    unfold condTable
    rw [hmass]
    by_cases ho : rowTag o = j
    · rw [if_pos ho, hqpoint, ho]
      exact mul_div_cancel_left₀ _ hj
    · rw [if_neg ho, hout j o a ho]
  have hsplit := packetScoreNat_split hq hsupport m w ℓ
  rw [show labelEntropy q rowTag = ∑ j, Real.negMulLog (μ j) by
    simp only [labelEntropy, hmass, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]] at hsplit
  change packetScoreNat q m w ℓ = _
  rw [hsplit]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hmass]
  by_cases hj : μ j = 0
  · simp only [hj, zero_mul]
  · rw [hcond j hj]

/-- The literal mixed table has the original localizer marginal. -/
theorem mixtureTable_probability
    {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
    (μ : I → ℝ) (p : I → O → A → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : ∑ j, μ j = 1)
    (hp : ∀ j o a, 0 ≤ p j o a)
    (hprob : ∀ j, μ j ≠ 0 → (∑ o, ∑ a, p j o a) = 1) :
    (∀ o a, 0 ≤ mixtureTable μ p o a) ∧
      (∑ o, ∑ a, mixtureTable μ p o a) = 1 := by
  refine ⟨fun o a => Finset.sum_nonneg (fun j _ => mul_nonneg (hμ j) (hp j o a)), ?_⟩
  calc
    _ = ∑ o, ∑ j, ∑ a, μ j * p j o a := by
      unfold mixtureTable
      apply Finset.sum_congr rfl
      intro o _
      exact Finset.sum_comm
    _ = ∑ j, ∑ o, ∑ a, μ j * p j o a := Finset.sum_comm
    _ = ∑ j, μ j := by
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← Finset.mul_sum]
      by_cases hj : μ j = 0
      · simp only [hj, zero_mul]
      · rw [hprob j hj, mul_one]
    _ = 1 := hμsum

theorem PacketSystem.endpointLaw_mixture (S : PacketSystem)
    {I : Type*} [Fintype I] {k : ℕ} (μ : I → ℝ)
    (p : I → Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : ∑ j, μ j = 1)
    (hp : ∀ j o a, 0 ≤ p j o a)
    (hlaw : ∀ j, μ j ≠ 0 → (PacketSystem.EndpointLaw S) (p j) D) :
    (PacketSystem.EndpointLaw S) (mixtureTable μ p) D := by
  have hprob := mixtureTable_probability μ p hμ hμsum hp
    (fun j hj => (hlaw j hj).2.1)
  refine ⟨hprob.1, hprob.2, ?_⟩
  intro o a hoa
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun j _ => mul_nonneg (hμ j) (hp j o a))).mp hoa
  have hμj : μ j ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hj)).1
  have hpj : 0 < p j o a := pos_of_mul_pos_right hj (hμ j)
  exact (hlaw j hμj).2.2 o a hpj

private theorem PacketSystem.scoreNat_eq_packetScoreNat (S : PacketSystem)
    {k : ℕ} (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (γ : ℝ) (hp : ∀ o a, 0 ≤ p o a) :
    (PacketSystem.scoreNat S) γ p D = packetScoreNat p (PacketSystem.mass S)
      (fun a => apWeight γ (D a).b (D a).a) (PacketSystem.ℓ S) := by
  exact (packetScoreNat_eq_frozen p hp (PacketSystem.mass S)
    (fun a => apWeight γ (D a).b (D a).a) (PacketSystem.ℓ S)).symm

/-- Mixture identity for the actual packet score and its actual masses. -/
theorem PacketSystem.scoreNat_mixture (S : PacketSystem)
    {I : Type*} [Fintype I] {k : ℕ} (μ : I → ℝ)
    (p : I → Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (rowTag : Fin S.m → I) (colTag : Fin k → I) (γ : ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hp : ∀ j o a, 0 ≤ p j o a)
    (hprob : ∀ j, μ j ≠ 0 → (∑ o, ∑ a, p j o a) = 1)
    (hsupp : ∀ j o a, p j o a ≠ 0 → rowTag o = j ∧ colTag a = j) :
    (PacketSystem.scoreNat S) γ (mixtureTable μ p) D = (∑ j, Real.negMulLog (μ j)) +
      ∑ j, μ j * (PacketSystem.scoreNat S) γ (p j) D := by
  rw [PacketSystem.scoreNat_eq_packetScoreNat S (mixtureTable μ p) D γ
    (fun o a => Finset.sum_nonneg (fun j _ => mul_nonneg (hμ j) (hp j o a)))]
  have heq (j : I) := PacketSystem.scoreNat_eq_packetScoreNat S (p j) D γ (hp j)
  simp_rw [heq]
  exact packetScoreNat_mixture μ p rowTag colTag hμ hp hprob hsupp _ _ _

/-- Lower comparisons on the actual conditional laws glue with their
current marginal, including the geometric-localizer entropy. -/
theorem PacketSystem.scoreNat_mixture_lower (S : PacketSystem)
    {I : Type*} [Fintype I] {k : ℕ} (μ : I → ℝ)
    (p : I → Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (rowTag : Fin S.m → I) (colTag : Fin k → I) (γ : ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hp : ∀ j o a, 0 ≤ p j o a)
    (hprob : ∀ j, μ j ≠ 0 → (∑ o, ∑ a, p j o a) = 1)
    (hsupp : ∀ j o a, p j o a ≠ 0 → rowTag o = j ∧ colTag a = j)
    (A error : I → ℝ)
    (hcomp : ∀ j, μ j ≠ 0 → A j ≤ (PacketSystem.scoreNat S) γ (p j) D + error j) :
    (∑ j, Real.negMulLog (μ j)) + (∑ j, μ j * A j) ≤
      (PacketSystem.scoreNat S) γ (mixtureTable μ p) D + ∑ j, μ j * error j := by
  rw [(PacketSystem.scoreNat_mixture S) μ p D rowTag colTag γ hμ hp hprob hsupp]
  have hsum : (∑ j, μ j * A j) ≤ ∑ j, μ j * ((PacketSystem.scoreNat S) γ (p j) D + error j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : μ j = 0
    · simp only [hj, zero_mul, le_rfl]
    · exact mul_le_mul_of_nonneg_left (hcomp j hj) (hμ j)
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  linarith

/-- Apply the fixed-class growth estimate to the mixed earlier test.
Its threshold precedes all finite alphabets, laws, and localizer marginals. -/
theorem earlier_test_mixture_bound {γ β : ℝ} (hgrowth : PacketGrowth γ β)
    (B : ClassBounds) (hB : (ClassBounds.Valid B)) (ν : ℝ) (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, (PacketSystem.InClass S) B → S.ε < ε₀ →
      ∀ K₀ : ℝ, (PacketSystem.RootBoundedS S) γ K₀ →
      ∀ (I : Type) [Fintype I] (k : ℕ) (μ : I → ℝ)
        (p : I → Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
        (rowTag : Fin S.m → I) (colTag : Fin k → I) (A error : I → ℝ),
      (∀ j, 0 ≤ μ j) → (∑ j, μ j) = 1 →
      (∀ j o a, 0 ≤ p j o a) →
      (∀ j, μ j ≠ 0 → (PacketSystem.EndpointLaw S) (p j) D) →
      (∀ j o a, p j o a ≠ 0 → rowTag o = j ∧ colTag a = j) →
      (∀ j, μ j ≠ 0 → A j ≤ (PacketSystem.scoreNat S) γ (p j) D + error j) →
      (∑ j, Real.negMulLog (μ j)) + (∑ j, μ j * A j) ≤
        (K₀ + (β + ν) * S.t) * (PacketSystem.ℓ S) + ∑ j, μ j * error j := by
  obtain ⟨ε₀, hε₀, hbound⟩ := hgrowth B hB ν hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε K₀ hK I _ k μ p D rowTag colTag A error hμ hμsum hp hlaw hsupp hcomp
  have hprob : ∀ j, μ j ≠ 0 → (∑ o, ∑ a, p j o a) = 1 :=
    fun j hj => (hlaw j hj).2.1
  have hlower := (PacketSystem.scoreNat_mixture_lower S) μ p D rowTag colTag γ hμ hp hprob hsupp A error hcomp
  have hupper := hbound S hS hε K₀ hK k (mixtureTable μ p) D
    ((PacketSystem.endpointLaw_mixture S) μ p D hμ hμsum hp hlaw)
  exact hlower.trans (add_le_add hupper le_rfl)

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
