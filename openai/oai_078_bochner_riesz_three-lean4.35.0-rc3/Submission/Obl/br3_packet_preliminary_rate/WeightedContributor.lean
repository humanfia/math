/- Generalized from this LOT, obligation o044, session x0159, commit e5fc162cb12d,
   file Submission/Lib/BR3PacketScore/ContributorChain.lean.
   Original attribution: Adapted from here:o044; finite packet-score calculus
   of Sections 9-10, developed by x0159 on o044 branch x0159. -/

import Submission.Obl.br3_packet_preliminary_rate.Bridge
import Submission.Obl.br3_packet_preliminary_rate.Contributor
import Submission.Obl.br3_packet_preliminary_rate.WeightedLaw

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical
open Score

variable {O D Z I C : Type*} [Fintype O] [Fintype D] [Fintype Z] [Fintype I] [Fintype C]
  [DecidableEq Z]
  [MeasurableSpace O] [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace I]
  [MeasurableSpace C] [MeasurableSingletonClass O] [MeasurableSingletonClass D]
  [MeasurableSingletonClass Z] [MeasurableSingletonClass I] [MeasurableSingletonClass C]

/-- A coarse physical mass bound by a sum of coefficient energies transfers to
an actual coefficient law, with one time entropy and a coarse prediction cost.
The posterior contributor law keeps every original aperture marginal. -/
theorem endpoint_weighted_contributor_bound
    (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d) (hsum : ∑ o, ∑ d, p o d = 1)
    (m : O → ℝ) (hm : ∀ o, 0 ≤ m o) (hpos : ∀ o d, 0 < p o d → 0 < m o)
    (wt : D → ℝ) (ℓ : ℝ) (ζ : O → Z) (w : Z → I → ℝ)
    (hw : ∀ z i, 0 ≤ w z i) {B : ℝ} (hB : 0 < B)
    (hmass : ∀ o d, 0 < p o d → coarsenMass ζ m (ζ o) ≤ B * ∑ i, w (ζ o) i)
    (Ct : Z → C) (Dt : D → C) (htime : ∀ o d, 0 < p o d → Ct (ζ o) = Dt d) :
    let ν := weightedLaw (pairTable (coarsenTable ζ p)) Prod.fst w
    packetScoreNat p m wt ℓ ≤
      entropy (tableMeasure ν) (fun x => x.2) +
      (1 / 2 : ℝ) * conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1.2) +
      (3 / 2 : ℝ) * (∑ x, ν x * Real.log (w x.1.1 x.2)) +
      conditional (tableMeasure ν) (fun x => Ct x.1.1) (fun x => x.2) +
      (3 / 2 : ℝ) * conditional (tableMeasure ν) (fun x => x.1.1)
        (fun x => (x.2, Ct x.1.1)) +
      (3 / 2 : ℝ) * Real.log B + (ℓ / 2) * ∑ o, ∑ d, p o d * wt d := by
  classical
  dsimp only
  let pZ := coarsenTable ζ p
  let mZ := coarsenMass ζ m
  let pi : Z × D → ℝ := pairTable pZ
  let ν := weightedLaw pi Prod.fst w
  have hpZ : ∀ z d, 0 ≤ pZ z d := fun z d => Finset.sum_nonneg fun o _ => hp o d
  have hpZsum : ∑ z, ∑ d, pZ z d = 1 := by
    have h := sum_table_mul_comp ζ p (fun _ _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [← h, hsum]
  have hpi : ∀ x, 0 ≤ pi x := fun x => hpZ x.1 x.2
  have hpisum : ∑ x, pi x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hpZsum
  have hsupp : ∀ z d, 0 < pZ z d → ∃ o, ζ o = z ∧ 0 < p o d := by
    intro z d hz
    by_contra hcon
    push Not at hcon
    have : pZ z d ≤ 0 := Finset.sum_nonpos fun o ho =>
      hcon o (Finset.mem_filter.mp ho).2
    linarith
  have hmZpos (z : Z) (d : D) (hzd : 0 < pZ z d) : 0 < mZ z := by
    obtain ⟨o, ho, hpo⟩ := hsupp z d hzd
    apply lt_of_lt_of_le (hpos o d hpo)
    dsimp only [mZ, coarsenMass]
    rw [← ho]
    exact Finset.single_le_sum (fun o' _ => hm o')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ o, rfl⟩)
  have hden : ∀ x : Z × D, 0 < pi x → 0 < ∑ i, w x.1 i := by
    intro x hx
    obtain ⟨o, ho, hpo⟩ := hsupp x.1 x.2 hx
    have hmass' := hmass o x.2 hpo
    rw [ho] at hmass'
    have hpositive := hmZpos x.1 x.2 hx
    nlinarith
  have hν : ∀ x, 0 ≤ ν x := weightedLaw_nonneg pi Prod.fst w hpi hw
  have hνsum : ∑ x, ν x = 1 := weightedLaw_sum pi Prod.fst w hpi hpisum hden
  letI : IsProbabilityMeasure (tableMeasure ν) := tableMeasure_probability ν hν hνsum
  have h1 := packetScoreNat_le_coarsen ζ p m wt ℓ hp hsum hm hpos
  have h2 := packetScoreNat_eq_pairEntropy pZ hpZ hpZsum mZ wt ℓ
  have hW : ∑ z, ∑ d, pZ z d * wt d = ∑ o, ∑ d, p o d * wt d :=
    (sum_table_mul_comp ζ p (fun _ d => wt d)).symm
  have h3 : ∑ z, ∑ d, pZ z d * Real.log (mZ z) ≤
      Real.log B + ∑ z, ∑ d, pZ z d * Real.log (∑ i, w z i) := by
    have hconst : ∑ z, ∑ d, pZ z d * Real.log B = Real.log B := by
      simp_rw [← Finset.sum_mul]
      rw [hpZsum, one_mul]
    rw [← hconst, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    rcases (hpZ z d).eq_or_lt with hzero | hzd
    · simp [← hzero]
    · obtain ⟨o, ho, hpo⟩ := hsupp z d hzd
      have hmass' := hmass o d hpo
      rw [ho] at hmass'
      have hden' : 0 < ∑ i, w z i := hden (z, d) hzd
      have hlog : Real.log (mZ z) ≤ Real.log B + Real.log (∑ i, w z i) := by
        rw [← Real.log_mul hB.ne' hden'.ne']
        exact Real.log_le_log (hmZpos z d hzd) hmass'
      nlinarith
  obtain ⟨hU1, hU2⟩ := weightedLaw_conditional pi Prod.fst w hpi hpisum hw hden
  have hind : conditional (tableMeasure ν) (fun x => x.2) (fun x => (x.1.1, x.1.2)) =
      conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1.1) := by
    show conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1) = _
    exact hU2.trans hU1.symm
  have hmean : ∑ x, ν x * Real.log (∑ i, w x.1.1 i) =
      ∑ z, ∑ d, pZ z d * Real.log (∑ i, w z i) := by
    rw [weightedLaw_expectation pi Prod.fst w hpi hden
      (fun y => Real.log (∑ i, w y.1 i)), Fintype.sum_prod_type]
    rfl
  have hcost : conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1.1) =
      (∑ z, ∑ d, pZ z d * Real.log (∑ i, w z i)) -
        ∑ x, ν x * Real.log (w x.1.1 x.2) := by
    rw [hU1]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hmean]
  have hHZ : entropy (tableMeasure pi) (fun y : Z × D => y.1) =
      entropy (tableMeasure ν) (fun x => x.1.1) :=
    (entropy_weightedLaw_fst pi Prod.fst w hpi hw hden Prod.fst Measurable.of_discrete).symm
  have hHZD : conditional (tableMeasure pi) (fun y : Z × D => y.1) (fun y => y.2) =
      conditional (tableMeasure ν) (fun x => x.1.1) (fun x => x.1.2) := by
    unfold conditional
    rw [← entropy_weightedLaw_fst pi Prod.fst w hpi hw hden
      (fun y : Z × D => (y.1, y.2)) Measurable.of_discrete,
      ← entropy_weightedLaw_fst pi Prod.fst w hpi hw hden
        (fun y : Z × D => y.2) Measurable.of_discrete]
  have hCD : (fun x : (Z × D) × I => Ct x.1.1) =ᵐ[tableMeasure ν]
      fun x => Dt x.1.2 := by
    rw [Filter.EventuallyEq, ae_iff, tableMeasure_apply ν hν, ENNReal.ofReal_eq_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with hx
    · rcases (hν x).eq_or_lt with hzero | hpositive
      · exact hzero.symm
      · exfalso
        obtain ⟨hpix, -, -⟩ := weightedLaw_support pi Prod.fst w hpi hw hden x hpositive
        obtain ⟨o, ho, hpo⟩ := hsupp x.1.1 x.1.2 hpix
        exact hx (ho ▸ htime o x.1.2 hpo)
    · rfl
  have h6 := contributor_score_le_ae (tableMeasure ν) (T := fun x => x.2)
    (Z := fun x => x.1.1) (D := fun x => x.1.2) (C := fun x => Ct x.1.1)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Ct (fun _ => rfl) Dt Measurable.of_discrete hCD hind
  rw [h2, hHZ, hHZD, hW] at h1
  rw [hcost] at h6
  change packetScoreNat p m wt ℓ ≤ _
  linarith

end Submission.Obl.br3_packet_preliminary_rate
