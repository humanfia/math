/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Pointwise.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Lib.BR3PacketFinite.Information

/-!
# A pointwise lower bound for conditional mutual information

For a finite probability table `p` and labels `A, B, C`, write `m_X(ω)` for the mass
of the fibre of the label `X` through `ω`. Then

  `information A B C = ∑ ω, p ω * log (m_ABC m_C / (m_AC m_BC))`,

and the samples on which the logarithmic ratio is below `L` contribute at least
`-1` in total (by `log t ≥ 1 - 1/t` and `∑ ω, p ω m_AC m_BC/(m_ABC m_C) ≤ 1`).
Hence `information A B C ≥ L * P(ratio ≥ e^L) - 1` for `L ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Real
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open scoped Classical

variable {Ω S T U : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  [Fintype S] [Fintype T] [Fintype U]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T] [MeasurableSingletonClass U]

/-- The fibre mass through a sample. -/
noncomputable def fm {X : Type*} (p : Ω → ℝ) (L : Ω → X) (ω : Ω) : ℝ :=
  fiberMass p L (L ω)

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem fm_nonneg {X : Type*} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (L : Ω → X) (ω : Ω) :
    0 ≤ fm p L ω := by
  unfold fm fiberMass
  exact Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [hp ω']

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem fm_pos {X : Type*} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (L : Ω → X) {ω : Ω}
    (hω : 0 < p ω) : 0 < fm p L ω :=
  fiber_mass_pos p hp L ω hω

/-- Conditional mutual information as an expectation of a logarithmic ratio. -/
theorem information_table_eq_sum (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (A : Ω → S) (B : Ω → T) (C : Ω → U) :
    information (tableMeasure p) A B C =
      ∑ ω, p ω * (Real.log (fm p (fun v => (A v, B v, C v)) ω) + Real.log (fm p C ω) -
        Real.log (fm p (fun v => (A v, C v)) ω) - Real.log (fm p (fun v => (B v, C v)) ω)) := by
  unfold information
  rw [entropy_table_expectation p hp hsum, entropy_table_expectation p hp hsum,
    entropy_table_expectation p hp hsum, entropy_table_expectation p hp hsum]
  unfold fm
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace S]
  [MeasurableSpace T] [MeasurableSpace U] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U] [Fintype U] [Fintype T] in
/-- The marginal of a pair label. -/
theorem sum_fiberMass_pair (p : Ω → ℝ) (A : Ω → S) (C : Ω → U) (c : U) :
    ∑ a, fiberMass p (fun v => (A v, C v)) (a, c) = fiberMass p C c := by
  unfold fiberMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : C ω = c
  · rw [Finset.sum_eq_single (A ω)]
    · simp [hc]
    · intro a _ ha
      simp only [Prod.mk.injEq]
      rw [ite_eq_right_iff.mpr]
      intro h
      exact absurd h.1.symm ha
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [hc]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace S]
  [MeasurableSpace T] [MeasurableSpace U] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U] [Fintype S] [Fintype T] in
theorem sum_fiberMass_eq (p : Ω → ℝ) (C : Ω → U) :
    ∑ c, fiberMass p C c = ∑ ω, p ω := by
  have h := fiber_sum_mul p C (fun _ => (1 : ℝ))
  simpa using h

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace S]
  [MeasurableSpace T] [MeasurableSpace U] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U] in
/-- The total reciprocal ratio is at most one. -/
theorem sum_inverse_ratio_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (A : Ω → S) (B : Ω → T) (C : Ω → U) :
    ∑ ω, p ω * (fm p (fun v => (A v, C v)) ω * fm p (fun v => (B v, C v)) ω /
      (fm p (fun v => (A v, B v, C v)) ω * fm p C ω)) ≤ 1 := by
  set mAC := fiberMass p (fun v => (A v, C v))
  set mBC := fiberMass p (fun v => (B v, C v))
  set mABC := fiberMass p (fun v => (A v, B v, C v))
  set mC := fiberMass p C
  -- the ratio as a function of the triple
  let F : S × T × U → ℝ := fun x =>
    mAC (x.1, x.2.2) * mBC (x.2.1, x.2.2) / (mABC x * mC x.2.2)
  have hF : ∀ ω, fm p (fun v => (A v, C v)) ω * fm p (fun v => (B v, C v)) ω /
      (fm p (fun v => (A v, B v, C v)) ω * fm p C ω) = F (A ω, B ω, C ω) := by
    intro ω; rfl
  simp_rw [hF]
  rw [← fiber_sum_mul p (fun v => (A v, B v, C v)) F]
  -- each triple contributes at most `mAC * mBC / mC`
  have hpt : ∀ x : S × T × U, mABC x * F x ≤
      mAC (x.1, x.2.2) * mBC (x.2.1, x.2.2) / mC x.2.2 := by
    intro x
    have hx0 : 0 ≤ mABC x := by
      simp only [mABC, fiberMass]
      exact Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [hp ω']
    have hAC0 : 0 ≤ mAC (x.1, x.2.2) := by
      simp only [mAC, fiberMass]
      exact Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [hp ω']
    have hBC0 : 0 ≤ mBC (x.2.1, x.2.2) := by
      simp only [mBC, fiberMass]
      exact Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [hp ω']
    have hC0 : 0 ≤ mC x.2.2 := by
      simp only [mC, fiberMass]
      exact Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [hp ω']
    rcases hx0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact div_nonneg (mul_nonneg hAC0 hBC0) hC0
    · simp only [F]
      rcases hC0.eq_or_lt with hc0 | hcpos
      · rw [← hc0]; simp
      · rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hpos hcpos) hcpos]
        nlinarith [mul_nonneg hAC0 hBC0]
  calc
    ∑ x, mABC x * F x ≤ ∑ x : S × T × U, mAC (x.1, x.2.2) * mBC (x.2.1, x.2.2) / mC x.2.2 :=
      Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ c, (∑ a, mAC (a, c)) * (∑ b, mBC (b, c)) / mC c := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      have hsw : ∀ a : S, ∑ b : T, ∑ c : U, mAC (a, c) * mBC (b, c) / mC c =
          ∑ c : U, ∑ b : T, mAC (a, c) * mBC (b, c) / mC c := fun a => Finset.sum_comm
      simp_rw [hsw]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_div]
    _ = ∑ c, mC c * mC c / mC c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [sum_fiberMass_pair p A C c, sum_fiberMass_pair p B C c]
    _ ≤ ∑ c, mC c := by
      apply Finset.sum_le_sum
      intro c _
      by_cases h : mC c = 0
      · rw [h]; simp
      · rw [mul_div_assoc, div_self h, mul_one]
    _ = 1 := by rw [sum_fiberMass_eq, hsum]

/-- The pointwise good-set bound: samples whose logarithmic ratio is at least `L`
contribute `L` each, and all other samples cost at most `1` in total. -/
theorem information_ge_good (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (A : Ω → S) (B : Ω → T) (C : Ω → U) (L : ℝ) :
    L * (∑ ω, if Real.exp L * (fm p (fun v => (A v, C v)) ω *
        fm p (fun v => (B v, C v)) ω) ≤ fm p (fun v => (A v, B v, C v)) ω * fm p C ω
      then p ω else 0) - 1 ≤ information (tableMeasure p) A B C := by
  rw [information_table_eq_sum p hp hsum]
  set mAC := fm p (fun v => (A v, C v))
  set mBC := fm p (fun v => (B v, C v))
  set mABC := fm p (fun v => (A v, B v, C v))
  set mC := fm p C
  have hterm : ∀ ω, (L * (if Real.exp L * (mAC ω * mBC ω) ≤ mABC ω * mC ω then p ω else 0)) -
      p ω * (mAC ω * mBC ω / (mABC ω * mC ω)) ≤
      p ω * (Real.log (mABC ω) + Real.log (mC ω) - Real.log (mAC ω) - Real.log (mBC ω)) := by
    intro ω
    rcases (hp ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hAC := fm_pos hp (fun v => (A v, C v)) hpos
      have hBC := fm_pos hp (fun v => (B v, C v)) hpos
      have hABC := fm_pos hp (fun v => (A v, B v, C v)) hpos
      have hC := fm_pos hp C hpos
      set R := mABC ω * mC ω / (mAC ω * mBC ω) with hR
      have hRpos : 0 < R := by positivity
      have hlog : Real.log (mABC ω) + Real.log (mC ω) - Real.log (mAC ω) -
          Real.log (mBC ω) = Real.log R := by
        rw [hR, Real.log_div (by positivity) (by positivity),
          Real.log_mul hABC.ne' hC.ne', Real.log_mul hAC.ne' hBC.ne']
        ring
      have hinv : mAC ω * mBC ω / (mABC ω * mC ω) = R⁻¹ := by
        rw [hR, inv_div]
      rw [hlog, hinv]
      -- `log R ≥ 1 - 1/R`
      have hlow : 1 - R⁻¹ ≤ Real.log R := by
        have := Real.add_one_le_exp (-Real.log R)
        rw [Real.exp_neg, Real.exp_log hRpos] at this
        linarith
      split_ifs with hg
      · -- good sample: `log R ≥ L`
        have hRL : Real.exp L ≤ R := by
          rw [hR, le_div_iff₀ (by positivity)]
          exact hg
        have hlogL : L ≤ Real.log R := by
          rw [← Real.log_exp L]
          exact Real.log_le_log (Real.exp_pos L) hRL
        have hinvpos : 0 ≤ p ω * R⁻¹ := by positivity
        nlinarith
      · nlinarith [inv_pos.mpr hRpos]
  have hsumterm := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hterm ω
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsumterm
  have hinv := sum_inverse_ratio_le p hp hsum A B C
  linarith

omit [Fintype Ω] [MeasurableSingletonClass Ω] in
/-- The unconditional mutual information is the conditional one given a constant. -/
theorem mutual_eq_information_unit (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Ω → S} {B : Ω → T} (hA : Measurable A) (hB : Measurable B) :
    mutualInformation μ A B = information μ A B (fun _ => ()) := by
  have hc : Measurable (fun _ : Ω => ()) := measurable_const
  have h1 : entropy μ (fun ω => (A ω, ())) = entropy μ A :=
    entropy_eq_of_maps μ (hA.prodMk hc) hA Prod.fst (fun a => (a, ()))
      (fun ω => rfl) (fun ω => rfl)
  have h2 : entropy μ (fun ω => (B ω, ())) = entropy μ B :=
    entropy_eq_of_maps μ (hB.prodMk hc) hB Prod.fst (fun b => (b, ()))
      (fun ω => rfl) (fun ω => rfl)
  have h3 : entropy μ (fun ω => (A ω, B ω, ())) = entropy μ (fun ω => (A ω, B ω)) :=
    entropy_eq_of_maps μ (hA.prodMk (hB.prodMk hc)) (hA.prodMk hB)
      (fun x => (x.1, x.2.1)) (fun x => (x.1, x.2, ())) (fun ω => rfl) (fun ω => rfl)
  have h4 : entropy μ (fun _ : Ω => ()) = 0 := by
    unfold entropy
    rw [Measure.map_const, measure_univ, one_smul]
    exact ProbabilityTheory.measureEntropy_dirac _
  unfold mutualInformation information
  rw [h1, h2, h3, h4]
  ring

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
