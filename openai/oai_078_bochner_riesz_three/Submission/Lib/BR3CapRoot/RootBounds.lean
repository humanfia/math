import Submission.Lib.BR3RateModel
import Submission.Lib.BR3Transport
import Submission.Lib.BR3PacketFinite.RelativeEntropy

namespace Submission.Lib.BR3CapRoot

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel (CapMassBound)
open Submission.Lib.BR3PacketFinite.Information (homogeneous_log_sum)

/-- Cap mass bounds control every compatible stochastic root test. -/
theorem table_score_le_of_cap_mass {I J : Type*} [Fintype I] [Fintype J]
    {ρ h : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (p : I → J → ℝ) (μ : I → ℝ) (cap : J → Finset I) (w : J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, ∑ j, p i j = μ i)
    (hsupport : ∀ i j, 0 < p i j → i ∈ cap j)
    (hcap : ∀ j, ∑ i ∈ cap j, μ i ≤ ρ ^ (w j - h)) :
    (∑ i, ∑ j, p i j * w j) - tableInformation p / Real.log (1 / ρ) ≤ h := by
  classical
  let ν : J → ℝ := fun j => ∑ i, p i j
  have hμ (i : I) : 0 ≤ μ i := by
    rw [← hrow]
    exact sum_nonneg (fun j _ => hp i j)
  have hν (j : J) : 0 ≤ ν j := sum_nonneg (fun i _ => hp i j)
  have hμpos (i : I) (j : J) (hij : 0 < p i j) : 0 < μ i := by
    rw [← hrow]
    exact hij.trans_le (single_le_sum (fun k _ => hp i k) (mem_univ j))
  have hout (i : I) (j : J) (hi : i ∉ cap j) : p i j = 0 := by
    by_contra hij
    exact hi (hsupport i j (lt_of_le_of_ne (hp i j) (Ne.symm hij)))
  have hcapsum (j : J) : (∑ i ∈ cap j, p i j) = ν j :=
    sum_subset (subset_univ _) (fun i _ hi => hout i j hi)
  have hℓ : Real.log (1 / ρ) = -Real.log ρ := by simp
  have hcolumn (j : J) :
      (∑ i, p i j * (Real.log (ν j) - Real.log (p i j) + Real.log (μ i))) ≤
        ν j * (h - w j) * Real.log (1 / ρ) := by
    rcases (hν j).eq_or_lt with hz | hpos
    · have hpzero (i : I) : p i j = 0 := by
        have hh := single_le_sum (s := univ) (fun k _ => hp k j) (mem_univ i)
        change p i j ≤ ν j at hh
        linarith [hp i j]
      simp [hpzero, ← hz]
    · have hmasspos : 0 < ∑ i ∈ cap j, μ i := by
        obtain ⟨i, hi, hpi⟩ := (sum_pos_iff_of_nonneg (fun i _ => hp i j)).mp hpos
        exact (hμpos i j hpi).trans_le
          (single_le_sum (fun i _ => hμ i) (hsupport i j hpi))
      have hg := homogeneous_log_sum (cap j) μ (fun i => p i j)
        (fun i _ => hμ i) (fun i _ => hp i j) (fun i _ => hμpos i j)
      rw [hcapsum] at hg
      have hsum : (∑ i ∈ cap j, p i j * (Real.log (p i j) - Real.log (μ i))) =
          ∑ i, p i j * (Real.log (p i j) - Real.log (μ i)) := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        simp only [hout i j hi, zero_mul]
      rw [hsum] at hg
      have hlog := Real.log_le_log hmasspos (hcap j)
      rw [Real.log_rpow hρ] at hlog
      have hlog' := mul_le_mul_of_nonneg_left hlog hpos.le
      have heq : (∑ i, p i j * (Real.log (ν j) - Real.log (p i j) + Real.log (μ i))) =
          ν j * Real.log (ν j) - ∑ i, p i j * (Real.log (p i j) - Real.log (μ i)) := by
        calc
          _ = ∑ i, (p i j * Real.log (ν j) -
              p i j * (Real.log (p i j) - Real.log (μ i))) := by
            apply sum_congr rfl
            intro i _
            ring
          _ = _ := by rw [sum_sub_distrib, ← sum_mul]
      rw [heq, hℓ]
      nlinarith only [hg, hlog']
  have htotal := sum_le_sum (s := univ) (fun j _ => hcolumn j)
  have hleft : (∑ j, ∑ i, p i j *
      (Real.log (ν j) - Real.log (p i j) + Real.log (μ i))) = -tableInformation p := by
    have hcol : (∑ j, ∑ i, p i j * Real.log (ν j)) =
        ∑ j, ν j * Real.log (ν j) := by simp only [← sum_mul, ν]
    have hrow' : (∑ j, ∑ i, p i j * Real.log (μ i)) =
        ∑ i, μ i * Real.log (μ i) := by
      rw [sum_comm]
      simp_rw [← sum_mul, hrow]
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hcol, hrow']
    unfold tableInformation massEntropy
    simp only [Real.negMulLog, neg_mul, sum_neg_distrib,
      Fintype.sum_prod_type, Function.uncurry_apply_pair]
    simp_rw [hrow]
    rw [sum_comm (f := fun j i => p i j * Real.log (p i j))]
    dsimp only [ν]
    ring
  have hright : (∑ j, ν j * (h - w j) * Real.log (1 / ρ)) =
      (h - ∑ i, ∑ j, p i j * w j) * Real.log (1 / ρ) := by
    have hνsum : (∑ j, ν j) = 1 := by dsimp [ν]; rw [sum_comm, hprob]
    have hw : (∑ j, ν j * w j) = ∑ i, ∑ j, p i j * w j := by
      dsimp [ν]
      simp_rw [sum_mul]
      rw [sum_comm]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hνsum, one_mul]
    rw [hw]
  rw [hleft, hright] at htotal
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hd := div_le_div_of_nonneg_right htotal hell.le
  rw [mul_div_cancel_right₀ _ hell.ne', neg_div] at hd
  linarith only [hd]

/-- Every cap-mass bound is the same level bound for all stochastic root
observations, with no loss depending on the number of labels or particles. -/
theorem rootBound_of_capMassBound {n : ℕ} {ρ γ L h : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ)
    (hμ : (∑ i, μ i) = 1) (H : CapMassBound ρ γ L μ V A₀ h) :
    RootBound ρ γ L μ V A₀ h := by
  classical
  intro m q b a r z w hq hrow hshape hcompat
  let cap : Fin m → Finset (Fin n) := fun j => univ.filter (fun i =>
    InRectangle (V i) (z j) (r j) (ρ ^ b j) (ρ ^ a j) ∧
    InRectangle (A₀ i) (w j) (r j) (ρ ^ b j) (ρ ^ a j))
  have hprob : (∑ i, ∑ j, q i j) = 1 := by simp_rw [hrow]; exact hμ
  have hs : ∀ i j, 0 < q i j → i ∈ cap j := by
    intro i j hij
    exact mem_filter.mpr ⟨mem_univ _, hcompat i j hij⟩
  have hc (j : Fin m) : (∑ i ∈ cap j, μ i) ≤
      ρ ^ (apertureWeight γ (b j) (a j) - h) := by
    have hh := H (b j) (a j) (r j) (z j) (w j)
      (hshape j).1 (hshape j).2.1 (hshape j).2.2.1 (hshape j).2.2.2
    simpa only [cap, InRectangle, and_assoc, apertureWeight] using hh
  have ht := table_score_le_of_cap_mass hρ hρ1 q μ cap
    (fun j => apertureWeight γ (b j) (a j)) hq hprob hrow hs hc
  rw [tableInformation_eq_sum q hq] at ht
  simp_rw [hrow] at ht
  simpa only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div] using ht

/-- Every frozen finite test carries the stochastic root bound at its cap level. -/
theorem rootBound_of_finiteCapData {γ ρ a : ℝ}
    (F : Submission.Lib.BR3RateModel.FiniteCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) : RootBound ρ γ (1 + a) F.μ F.V F.A₀ F.h := by
  apply rootBound_of_capMassBound hρ hρ1 F.μ F.V F.A₀ _ F.cap
  simp_rw [F.row]
  exact F.prob

end Submission.Lib.BR3CapRoot
