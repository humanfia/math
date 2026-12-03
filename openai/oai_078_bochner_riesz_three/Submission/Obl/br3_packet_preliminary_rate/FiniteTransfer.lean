import Submission.Obl.br3_packet_preliminary_rate.WeightedContributor
import Submission.Obl.br3_packet_preliminary_rate.ScoreBounds

set_option linter.unusedSectionVars false

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical
open Score
open Submission.Lib.BR3Homogenization

/-- A property on the positive support of a real table holds almost surely. -/
theorem ae_table_of_positive {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (P : Ω → Prop) (hP : ∀ x, 0 < p x → P x) : ∀ᵐ x ∂tableMeasure p, P x := by
  classical
  rw [ae_iff, tableMeasure_apply p hp, ENNReal.ofReal_eq_zero]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with hx
  · rcases (hp x).eq_or_lt with hz | hpos
    · exact hz.symm
    · exact (hx (hP x hpos)).elim
  · rfl

/-- The finite weighted contributor comparison, with explicit lists for both
its time and coarse prediction costs. No geometric or analytic structure is
assumed on the finite alphabets. -/
theorem exists_root_score_transfer_finite
    {O D I Z C T : Type*} [Fintype O] [Fintype D] [Fintype I] [Fintype Z] [Fintype C]
    [Fintype T] [Nonempty Z] [Nonempty C]
    [DecidableEq Z] [DecidableEq I] [DecidableEq C]
    [MeasurableSpace O] [MeasurableSpace D] [MeasurableSpace I] [MeasurableSpace Z]
    [MeasurableSpace C] [MeasurableSpace T]
    [MeasurableSingletonClass O] [MeasurableSingletonClass D] [MeasurableSingletonClass I]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass C] [MeasurableSingletonClass T]
    (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d) (hprob : ∑ o, ∑ d, p o d = 1)
    (m : O → ℝ) (hm : ∀ o, 0 ≤ m o) (hpos : ∀ o d, 0 < p o d → 0 < m o)
    (energy : I → ℝ) (he : ∀ i, 0 ≤ energy i) (wt : D → ℝ) (ℓ : ℝ)
    (ζ : O → Z) (cand : Z → Finset I) (Ct : Z → C) (Dt : D → C)
    (htime : ∀ o d, 0 < p o d → Ct (ζ o) = Dt d)
    {B : ℝ} (hB : 0 < B)
    (hmass : ∀ o d, 0 < p o d →
      0 < ∑ i ∈ cand (ζ o), energy i ∧
      coarsenMass ζ m (ζ o) ≤ B * ∑ i ∈ cand (ζ o), energy i)
    (cells : Finset Z) (times : Finset C)
    (hcells : ∀ o d, 0 < p o d → ζ o ∈ cells)
    (htimes : ∀ z ∈ cells, Ct z ∈ times)
    {NB L : ℕ} (hNBpos : 0 < NB) (hLpos : 0 < L)
    (hNB : times.card ≤ NB)
    (hL : ∀ i c, (cells.filter (fun z => Ct z = c ∧ i ∈ cand z)).card ≤ L)
    (tag : I → D → T) :
    ∃ q : I → (D × T) → ℝ,
      (∀ i j, 0 ≤ q i j) ∧ (∑ i, ∑ j, q i j = 1) ∧
      (∀ i j, 0 < q i j → 0 < energy i ∧
        ∃ o d, 0 < p o d ∧ i ∈ cand (ζ o) ∧ j = (d, tag i d)) ∧
      frozenScore p m wt ℓ ≤ frozenScore q energy (fun j => wt j.1) ℓ +
        Real.log NB + (3 / 2 : ℝ) * Real.log L +
        (1 / 2 : ℝ) * Real.log (Fintype.card T) + (3 / 2 : ℝ) * Real.log B := by
  classical
  let pZ := coarsenTable ζ p
  let pi : Z × D → ℝ := pairTable pZ
  let w : Z → I → ℝ := fun z i => if i ∈ cand z then energy i else 0
  have hw : ∀ z i, 0 ≤ w z i := by intro z i; dsimp [w]; split_ifs; exact he i; exact le_rfl
  have hsumw (z : Z) : (∑ i, w z i) = ∑ i ∈ cand z, energy i := by
    simp only [w, Finset.sum_ite_mem, Finset.univ_inter]
  have hpZ : ∀ z d, 0 ≤ pZ z d := fun z d => Finset.sum_nonneg fun o _ => hp o d
  have hpZsum : ∑ z, ∑ d, pZ z d = 1 := by
    have h := sum_table_mul_comp ζ p (fun _ _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [← h, hprob]
  have hpi : ∀ x, 0 ≤ pi x := fun x => hpZ x.1 x.2
  have hpisum : ∑ x, pi x = 1 := by rw [Fintype.sum_prod_type]; exact hpZsum
  have hsupp : ∀ z d, 0 < pZ z d → ∃ o, ζ o = z ∧ 0 < p o d := by
    intro z d hz
    by_contra hcon
    push Not at hcon
    have : pZ z d ≤ 0 := Finset.sum_nonpos fun o ho => hcon o (Finset.mem_filter.mp ho).2
    linarith
  have hden : ∀ x : Z × D, 0 < pi x → 0 < ∑ i, w x.1 i := by
    intro x hx
    obtain ⟨o, ho, hpo⟩ := hsupp x.1 x.2 hx
    rw [hsumw, ← ho]
    exact (hmass o x.2 hpo).1
  let ν := weightedLaw pi Prod.fst w
  have hν : ∀ x, 0 ≤ ν x := weightedLaw_nonneg pi Prod.fst w hpi hw
  have hνsum : ∑ x, ν x = 1 := weightedLaw_sum pi Prod.fst w hpi hpisum hden
  letI : IsProbabilityMeasure (tableMeasure ν) := tableMeasure_probability ν hν hνsum
  have hsupport (x : (Z × D) × I) (hx : 0 < ν x) :
      0 < energy x.2 ∧ x.2 ∈ cand x.1.1 ∧ x.1.1 ∈ cells ∧
      ∃ o, 0 < p o x.1.2 ∧ ζ o = x.1.1 := by
    obtain ⟨hpix, hwix, -⟩ := weightedLaw_support pi Prod.fst w hpi hw hden x hx
    have hmem : x.2 ∈ cand x.1.1 := by
      by_contra hneg
      simp [w, hneg] at hwix
    have hei : 0 < energy x.2 := by simpa [w, hmem] using hwix
    obtain ⟨o, ho, hpo⟩ := hsupp x.1.1 x.1.2 hpix
    exact ⟨hei, hmem, ho ▸ hcells o x.1.2 hpo, o, hpo, ho⟩
  let q : I → (D × T) → ℝ := FiniteObservations.table ν (fun x => x.2)
    (fun x => (x.1.2, tag x.2 x.1.2))
  have hq : ∀ i j, 0 ≤ q i j := FiniteObservations.table_nonneg hν _ _
  have hqsum : ∑ i, ∑ j, q i j = 1 := by rw [FiniteObservations.table_total, hνsum]
  refine ⟨q, hq, hqsum, ?_, ?_⟩
  · intro i j hij
    obtain ⟨x, hxi, hxj, hx⟩ := (FiniteObservations.table_pos_iff hν
      (fun x => x.2) (fun x => (x.1.2, tag x.2 x.1.2)) i j).mp hij
    obtain ⟨hei, hmem, -, o, hpo, ho⟩ := hsupport x hx
    refine ⟨hxi ▸ hei, o, x.1.2, hpo, ?_, ?_⟩
    · simpa only [ho, hxi] using hmem
    · simpa only [hxi] using hxj.symm
  · have hout := endpoint_weighted_contributor_bound p hp hprob m hm hpos wt ℓ ζ w hw hB
      (fun o d hod => by rw [hsumw]; exact (hmass o d hod).2) Ct Dt htime
    have hroot := root_score_refinement_bound ν hν hνsum (fun x => x.2)
      (fun x => x.1.2) (fun x => tag x.2 x.1.2) energy wt ℓ
      (frozenScore q energy (fun j => wt j.1) ℓ) (le_refl _)
    have hlog : (∑ x, ν x * Real.log (w x.1.1 x.2)) =
        ∑ x, ν x * Real.log (energy x.2) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases (hν x).eq_or_lt with hz | hx
      · simp [← hz]
      · simp only [w, if_pos (hsupport x hx).2.1]
    have hweight : (∑ x, ν x * wt x.1.2) = ∑ o, ∑ d, p o d * wt d := by
      rw [weightedLaw_expectation pi Prod.fst w hpi hden (fun y => wt y.2),
        Fintype.sum_prod_type]
      exact (sum_table_mul_comp ζ p (fun _ d => wt d)).symm
    have htimecost : conditional (tableMeasure ν) (fun x => Ct x.1.1) (fun x => x.2) ≤
        Real.log NB := by
      apply conditional_le_log_of_ae_lists (tableMeasure ν) _ _ (fun _ => times) hNBpos
      · apply ae_table_of_positive ν hν
        intro x hx
        exact htimes _ (hsupport x hx).2.2.1
      · exact fun _ => hNB
    have hpredcost : conditional (tableMeasure ν) (fun x => x.1.1)
        (fun x => (x.2, Ct x.1.1)) ≤ Real.log L := by
      apply conditional_le_log_of_ae_lists (tableMeasure ν) _ _
        (fun y : I × C => cells.filter (fun z => Ct z = y.2 ∧ y.1 ∈ cand z)) hLpos
      · apply ae_table_of_positive ν hν
        intro x hx
        exact Finset.mem_filter.mpr ⟨(hsupport x hx).2.2.1, rfl, (hsupport x hx).2.1⟩
      · exact fun y => hL y.1 y.2
    dsimp only at hout
    rw [← frozenScore_eq_packetScoreNat p hp, hlog] at hout
    rw [hweight] at hroot
    change frozenScore p m wt ℓ ≤ _
    linarith

end Submission.Obl.br3_packet_preliminary_rate
