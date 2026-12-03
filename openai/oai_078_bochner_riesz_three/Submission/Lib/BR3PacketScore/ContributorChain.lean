/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketScore.ScoreLogSum
import Submission.Lib.BR3PacketScore.Bridge
import Submission.Lib.BR3PacketScore.Contributor
import Submission.Lib.BR3PacketScore.UniformContributor

/-!
# The contributor chain of Proposition 9.6 / Lemma 10.3, assembled

For an endpoint law `p` on (observation, aperture label) with masses `m`, a
coarsening `ζ` of the observation whose aggregated masses are at most `K` times
the number of potential contributors, `m_Z ≤ K · #𝒯_Z`, and a time label
determined by the coarse observation and (on the support) by the aperture
label, choose the contributor uniformly in `𝒯_Z` (x0156's accepted
`uniformCandidateLaw`).  Under that extended law

  `ℓ P_t ≤ H(T) + ½ H(T|D) + H(C|T) + (3/2) H(Z|T,C) + (3/2) log K + (ℓ/2) 𝔼 w`.

This chains `packetScoreNat_le_coarsen`, `packetScoreNat_eq_pairEntropy`, the mass
bound, `uniformCandidate_conditional` and `contributor_score_le_ae`; it is the
display (packet-trivial-identity) before the cap counts are inserted.
-/

open MeasureTheory Submission.Lib.BR3PacketFinite.Information Submission.Lib.BR3PacketCredit

namespace Submission.Lib.BR3PacketScore

section Transfer

variable {O T Q : Type*} [Fintype O] [Fintype T] [DecidableEq T] [DecidableEq Q]
  [MeasurableSpace O] [MeasurableSpace T] [MeasurableSingletonClass O]
  [MeasurableSingletonClass T]

/-- The uniform candidate extension has the original law as its first marginal. -/
theorem tableMeasure_uniformCandidate_map_fst (pi : O → ℝ) (query : O → Q)
    (cand : Q → Finset T) (hpi : ∀ o, 0 ≤ pi o) (hprob : (∑ o, pi o) = 1)
    (hne : ∀ o, 0 < pi o → (cand (query o)).Nonempty) :
    (tableMeasure (fun x : O × T => uniformCandidateLaw pi query cand x.1 x.2)).map
      Prod.fst = tableMeasure pi := by
  obtain ⟨hnn, hrow, -, -, -⟩ := uniformCandidateLaw_spec pi query cand hpi hprob hne
  apply Measure.ext_of_singleton
  intro o
  rw [Measure.map_apply measurable_fst (MeasurableSet.singleton o)]
  rw [tableMeasure_apply (fun x : O × T => uniformCandidateLaw pi query cand x.1 x.2)
    (fun x => hnn x.1 x.2)]
  rw [tableMeasure_apply pi hpi]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, ite_true]
    rw [hrow o, Finset.sum_eq_single o]
    · rw [if_pos (Set.mem_singleton o)]
    · intro b _ hb
      rw [if_neg (Set.mem_singleton_iff.not.mpr hb)]
    · simp
  · intro o' _ ho'
    simp [ho']
  · simp

/-- Entropies of labels of the original sample are unchanged by the extension. -/
theorem entropy_uniformCandidate_fst {S : Type*} [MeasurableSpace S]
    (pi : O → ℝ) (query : O → Q) (cand : Q → Finset T) (hpi : ∀ o, 0 ≤ pi o)
    (hprob : (∑ o, pi o) = 1) (hne : ∀ o, 0 < pi o → (cand (query o)).Nonempty)
    (X : O → S) (hX : Measurable X) :
    entropy (tableMeasure (fun x : O × T => uniformCandidateLaw pi query cand x.1 x.2))
      (fun x => X x.1) = entropy (tableMeasure pi) X := by
  unfold entropy
  rw [show (fun x : O × T => X x.1) = X ∘ Prod.fst from rfl,
    ← Measure.map_map hX measurable_fst,
    tableMeasure_uniformCandidate_map_fst pi query cand hpi hprob hne]

end Transfer

variable {O D Z T C : Type*} [Fintype O] [Fintype D] [Fintype Z] [Fintype T] [Fintype C]
  [DecidableEq Z] [DecidableEq T]
  [MeasurableSpace O] [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace T]
  [MeasurableSpace C]
  [MeasurableSingletonClass O] [MeasurableSingletonClass D] [MeasurableSingletonClass Z]
  [MeasurableSingletonClass T] [MeasurableSingletonClass C]

/-- **The contributor chain (packet-trivial-identity).** -/
theorem endpoint_contributor_bound (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d)
    (hsum : ∑ o, ∑ d, p o d = 1) (m : O → ℝ) (hm : ∀ o, 0 ≤ m o)
    (hpos : ∀ o d, 0 < p o d → 0 < m o) (wt : D → ℝ) (ℓ : ℝ)
    (ζ : O → Z) (cand : Z → Finset T) {K : ℝ} (hK : 0 < K)
    (hmass : ∀ o d, 0 < p o d →
      (cand (ζ o)).Nonempty ∧ coarsenMass ζ m (ζ o) ≤ K * (cand (ζ o)).card)
    (Ct : Z → C) (Dt : D → C) (htime : ∀ o d, 0 < p o d → Ct (ζ o) = Dt d) :
    packetScoreNat p m wt ℓ ≤
      entropy (tableMeasure (fun x : (Z × D) × T =>
          uniformCandidateLaw (pairTable (coarsenTable ζ p)) Prod.fst cand x.1 x.2))
          (fun x => x.2) +
      (1 / 2 : ℝ) * conditional (tableMeasure (fun x : (Z × D) × T =>
          uniformCandidateLaw (pairTable (coarsenTable ζ p)) Prod.fst cand x.1 x.2))
          (fun x => x.2) (fun x => x.1.2) +
      conditional (tableMeasure (fun x : (Z × D) × T =>
          uniformCandidateLaw (pairTable (coarsenTable ζ p)) Prod.fst cand x.1 x.2))
          (fun x => Ct x.1.1) (fun x => x.2) +
      (3 / 2 : ℝ) * conditional (tableMeasure (fun x : (Z × D) × T =>
          uniformCandidateLaw (pairTable (coarsenTable ζ p)) Prod.fst cand x.1 x.2))
          (fun x => x.1.1) (fun x => (x.2, Ct x.1.1)) +
      (3 / 2 : ℝ) * Real.log K + (ℓ / 2) * ∑ o, ∑ d, p o d * wt d := by
  classical
  set pZ := coarsenTable ζ p with hpZdef
  set mZ := coarsenMass ζ m with hmZdef
  set pi : Z × D → ℝ := pairTable pZ with hpidef
  set ν : (Z × D) × T → ℝ :=
    fun x => uniformCandidateLaw pi Prod.fst cand x.1 x.2 with hνdef
  -- the coarse law
  have hpZ : ∀ z d, 0 ≤ pZ z d := fun z d => Finset.sum_nonneg fun o _ => hp o d
  have hpZsum : ∑ z, ∑ d, pZ z d = 1 := by
    have h := sum_table_mul_comp ζ p (fun _ _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [← h, hsum]
  have hpi : ∀ x, 0 ≤ pi x := fun x => hpZ x.1 x.2
  have hpisum : ∑ x, pi x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hpZsum
  -- every positive coarse entry comes from a positive fine entry
  have hsupp : ∀ z d, 0 < pZ z d → ∃ o, ζ o = z ∧ 0 < p o d := by
    intro z d hz
    by_contra hcon
    push Not at hcon
    have : pZ z d ≤ 0 := Finset.sum_nonpos fun o ho =>
      hcon o (Finset.mem_filter.mp ho).2
    linarith
  have hne : ∀ x, 0 < pi x → (cand x.1).Nonempty := by
    intro x hx
    obtain ⟨o, ho, hpo⟩ := hsupp x.1 x.2 hx
    rw [← ho]
    exact (hmass o x.2 hpo).1
  -- (1) coarsening and (2) the bridge
  have h1 := packetScoreNat_le_coarsen ζ p m wt ℓ hp hsum hm hpos
  have h2 := packetScoreNat_eq_pairEntropy pZ hpZ hpZsum mZ wt ℓ
  have hW : ∑ z, ∑ d, pZ z d * wt d = ∑ o, ∑ d, p o d * wt d :=
    (sum_table_mul_comp ζ p (fun _ d => wt d)).symm
  -- (3) the mass bound
  have h3 : ∑ z, ∑ d, pZ z d * Real.log (mZ z) ≤
      Real.log K + ∑ z, ∑ d, pZ z d * Real.log ((cand z).card : ℝ) := by
    have hK' : ∑ z, ∑ d, pZ z d * Real.log K = Real.log K := by
      simp_rw [← Finset.sum_mul]
      rw [hpZsum, one_mul]
    rw [← hK', ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    rcases (hpZ z d).eq_or_lt with h0 | hzd
    · rw [← h0]
      simp
    · obtain ⟨o, ho, hpo⟩ := hsupp z d hzd
      obtain ⟨hcne, hle⟩ := hmass o d hpo
      rw [ho] at hcne hle
      have hmo : 0 < m o := hpos o d hpo
      have hmZ : 0 < mZ z := by
        refine lt_of_lt_of_le hmo ?_
        rw [hmZdef, coarsenMass, ← ho]
        exact Finset.single_le_sum (f := m) (fun o' _ => hm o')
          (Finset.mem_filter.mpr ⟨Finset.mem_univ o, rfl⟩)
      have hcard : (0 : ℝ) < (cand z).card := Nat.cast_pos.mpr hcne.card_pos
      have hlog : Real.log (mZ z) ≤ Real.log K + Real.log ((cand z).card : ℝ) := by
        rw [← Real.log_mul hK.ne' hcard.ne']
        exact Real.log_le_log hmZ hle
      nlinarith
  -- (4) the uniform contributor law
  obtain ⟨hU1, hU2⟩ := uniformCandidate_conditional pi Prod.fst cand hpi hpisum hne
  have hlogsum : ∑ x : Z × D, pi x * Real.log ((cand x.1).card : ℝ) =
      ∑ z, ∑ d, pZ z d * Real.log ((cand z).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    rfl
  -- the extended law
  obtain ⟨hnn, -, hνsum, -, -⟩ := uniformCandidateLaw_spec pi Prod.fst cand hpi hpisum hne
  have hν : ∀ x, 0 ≤ ν x := fun x => hnn x.1 x.2
  have hνsum' : ∑ x, ν x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hνsum
  have := tableMeasure_probability ν hν hνsum'
  -- (5) transfer of the coarse entropies to the extended law
  have hHZ : entropy (tableMeasure pi) (fun y : Z × D => y.1) =
      entropy (tableMeasure ν) (fun x => x.1.1) :=
    (entropy_uniformCandidate_fst pi Prod.fst cand hpi hpisum hne Prod.fst
      Measurable.of_discrete).symm
  have hHZD : conditional (tableMeasure pi) (fun y : Z × D => y.1) (fun y => y.2) =
      conditional (tableMeasure ν) (fun x => x.1.1) (fun x => x.1.2) := by
    unfold conditional
    rw [← entropy_uniformCandidate_fst pi Prod.fst cand hpi hpisum hne
        (fun y : Z × D => (y.1, y.2)) Measurable.of_discrete,
      ← entropy_uniformCandidate_fst pi Prod.fst cand hpi hpisum hne
        (fun y : Z × D => y.2) Measurable.of_discrete]
  -- the time label agrees with the aperture time almost surely
  have hpos_pi : ∀ x : (Z × D) × T, 0 < ν x → 0 < pi x.1 := by
    intro x hx
    simp only [hνdef, uniformCandidateLaw] at hx
    split_ifs at hx with hmem
    · by_contra hneg
      have h0 : pi x.1 = 0 := le_antisymm (not_lt.mp hneg) (hpi x.1)
      rw [h0, zero_div] at hx
      exact lt_irrefl 0 hx
    · exact absurd hx (lt_irrefl 0)
  have hCD : (fun x : (Z × D) × T => Ct x.1.1) =ᵐ[tableMeasure ν] fun x => Dt x.1.2 := by
    rw [Filter.EventuallyEq, ae_iff, tableMeasure_apply ν hν]
    rw [ENNReal.ofReal_eq_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with hx
    · rcases (hν x).eq_or_lt with h0 | hpos'
      · exact h0.symm
      · exfalso
        obtain ⟨o, ho, hpo⟩ := hsupp x.1.1 x.1.2 (hpos_pi x hpos')
        exact hx (ho ▸ htime o x.1.2 hpo)
    · rfl
  -- (6) the contributor calculation
  have hind : conditional (tableMeasure ν) (fun x => x.2) (fun x => (x.1.1, x.1.2)) =
      conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1.1) := by
    show conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1) = _
    rw [hU2]
    exact hU1.symm
  have h6 := contributor_score_le_ae (tableMeasure ν) (T := fun x => x.2)
    (Z := fun x => x.1.1) (D := fun x => x.1.2) (C := fun x => Ct x.1.1)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Ct (fun _ => rfl) Dt Measurable.of_discrete hCD hind
  -- (7) assemble
  have hTZ : conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1.1) =
      ∑ z, ∑ d, pZ z d * Real.log ((cand z).card : ℝ) := by
    rw [← hlogsum]
    exact hU1
  rw [h2, hHZ, hHZD, hW] at h1
  rw [hTZ] at h6
  linarith

end Submission.Lib.BR3PacketScore
