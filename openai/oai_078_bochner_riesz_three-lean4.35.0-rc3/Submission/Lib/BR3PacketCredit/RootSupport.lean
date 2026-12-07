/-
Adapted from: here:o044
Finite packet credit and candidate laws, developed by session x0156.
-/

import Submission.Lib.BR3Transport

/-!
Support-count bounds for the biased contributor laws used in Section 11.
The conclusion is the exact universal root-test premise of positive transport.
-/

namespace Submission.Lib.BR3PacketCredit

open scoped BigOperators
open Submission.Lib.BR3Transport

/-- The entropy score of an arbitrary joint table is controlled by the
cardinalities of its column supports. Its row marginal need not be uniform. -/
theorem table_score_le_of_cap_support
    {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1)
    (cap : J → Finset I) (w : J → ℝ)
    (hsupport : ∀ i j, 0 < p i j → i ∈ cap j)
    {lam g : ℝ} (hlam : 1 < lam)
    (hcap : ∀ j, ((cap j).card : ℝ) ≤ lam ^ (g - w j)) :
    (∑ i, ∑ j, p i j * w j) - tableInformation p / Real.log lam ≤
      g - massEntropy (fun i => ∑ j, p i j) / Real.log lam := by
  classical
  let v : J → ℝ := fun j => ∑ i, p i j
  have hv (j : J) : 0 ≤ v j := Finset.sum_nonneg fun i _ => hp i j
  have hout (i : I) (j : J) (hi : i ∉ cap j) : p i j = 0 := by
    by_contra hz
    exact hi (hsupport i j (lt_of_le_of_ne (hp i j) (Ne.symm hz)))
  have hcapsum (j : J) : (∑ i ∈ cap j, p i j) = v j := by
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hout i j hi
  have hcolumn (j : J) :
      (∑ i, p i j * (Real.log (v j) - Real.log (p i j))) ≤
        v j * ((g - w j) * Real.log lam) := by
    have hent := sum_mul_log_mass_le_finset (cap j) (fun i => p i j)
      (fun i _ => hp i j)
    rw [hcapsum] at hent
    have hsumeq :
        (∑ i ∈ cap j, p i j * (Real.log (v j) - Real.log (p i j))) =
          ∑ i, p i j * (Real.log (v j) - Real.log (p i j)) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [hout i j hi]
    rw [hsumeq] at hent
    rcases (hv j).eq_or_lt with hz | hpos
    · have hzero (i : I) : p i j = 0 := by
        have hi := Finset.single_le_sum (fun i _ => hp i j) (Finset.mem_univ i)
        change p i j ≤ v j at hi
        linarith [hp i j]
      simp [hzero, ← hz]
    · have hnonempty : (cap j).Nonempty := by
        apply Finset.card_pos.mp
        by_contra hcard
        have hempty : cap j = ∅ := Finset.card_eq_zero.mp (by omega)
        have hz := hcapsum j
        simp only [hempty, Finset.sum_empty] at hz
        linarith
      have hcardpos : 0 < ((cap j).card : ℝ) :=
        Nat.cast_pos.mpr hnonempty.card_pos
      have hlog := Real.log_le_log hcardpos (hcap j)
      rw [Real.log_rpow (by linarith : 0 < lam)] at hlog
      exact hent.trans (mul_le_mul_of_nonneg_left hlog hpos.le)
  have hcolsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcolumn j
  have hvsum : (∑ j, v j) = 1 := by
    dsimp [v]
    rw [Finset.sum_comm, hprob]
  have hentropy :
      (∑ j, ∑ i, p i j * (Real.log (v j) - Real.log (p i j))) =
        massEntropy (Function.uncurry p) - massEntropy v := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ j, v j * Real.log (v j)) -
      (∑ j, ∑ i, p i j * Real.log (p i j)) = _
    simp only [massEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib,
      Fintype.sum_prod_type, Function.uncurry_apply_pair]
    rw [Finset.sum_comm (f := fun j i => p i j * Real.log (p i j))]
    ring
  rw [hentropy] at hcolsum
  have hweight : (∑ i, ∑ j, p i j * w j) = ∑ j, v j * w j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rfl
  have hright :
      (∑ j, v j * ((g - w j) * Real.log lam)) =
        g * Real.log lam - (∑ j, v j * w j) * Real.log lam := by
    calc
      _ = (∑ j, v j * g * Real.log lam) -
          ∑ j, v j * w j * Real.log lam := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [← Finset.sum_mul, hvsum, one_mul]
  rw [hright] at hcolsum
  rw [hweight]
  unfold tableInformation
  change _ - (massEntropy (fun i => ∑ j, p i j) + massEntropy v -
    massEntropy (Function.uncurry p)) / Real.log lam ≤ _
  have hell : 0 < Real.log lam := Real.log_pos hlam
  apply (mul_le_mul_iff_right₀ hell).mp
  field_simp
  nlinarith

/-- The finite set of particles compatible with a root rectangle. -/
noncomputable def rootCap
    {n : ℕ} (e : ℝ) (V A : Fin n → ℂ) (b a : ℝ) (r z w : ℂ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    InRectangle (V i) z r (e ^ b) (e ^ a) ∧ InRectangle (A i) w r (e ^ b) (e ^ a)

/-- Counts of geometrically compatible particles establish every stochastic
root test required by the frozen transport premise. This uses only support
counts and the total row mass, so it also applies to biased particle laws. -/
theorem rootBound_of_cap_support
    {n : ℕ} (mu : Fin n → ℝ) (V A : Fin n → ℂ)
    {e gamma L g : ℝ} (he : 0 < e) (he1 : e < 1)
    (hmu : (∑ i, mu i) = 1)
    (hcap : ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ L →
      ∀ r z w : ℂ, ‖r‖ = 1 →
        ((rootCap e V A b a r z w).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight gamma b a)) :
    RootBound e gamma L mu V A
      (g - massEntropy mu / Real.log (1 / e)) := by
  classical
  intro m q b a r z w hq hrow hshape hcompat
  let cap : Fin m → Finset (Fin n) := fun j =>
    rootCap e V A (b j) (a j) (r j) (z j) (w j)
  have hprob : (∑ i, ∑ j, q i j) = 1 := by
    simp_rw [hrow]
    exact hmu
  have hs : ∀ i j, 0 < q i j → i ∈ cap j := by
    intro i j hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompat i j hij⟩
  have hc (j : Fin m) :
      ((cap j).card : ℝ) ≤ (1 / e) ^ (g - apertureWeight gamma (b j) (a j)) :=
    hcap (b j) (a j) (hshape j).1 (hshape j).2.1 (hshape j).2.2.1
      (r j) (z j) (w j) (hshape j).2.2.2
  have ht := table_score_le_of_cap_support q hq hprob cap
    (fun j => apertureWeight gamma (b j) (a j)) hs
    ((one_lt_div he).mpr he1) hc
  rw [tableInformation_eq_sum q hq] at ht
  simp_rw [hrow] at ht
  simpa only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div] using ht

end Submission.Lib.BR3PacketCredit
