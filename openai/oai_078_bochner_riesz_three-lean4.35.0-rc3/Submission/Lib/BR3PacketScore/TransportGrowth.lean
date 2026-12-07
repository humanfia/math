/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketScore.TrivialGrowth
import Submission.Lib.BR3PacketScore.TransportBridge
import Submission.Lib.BR3PacketScore.Pushforward

/-!
# The local transport bound of Lemma 10.3 (finite form)

Same contributor chain as Proposition 9.6, but the time and cap-count steps are
replaced by the positive-transport inequality for the contributor/aperture law:
if the `(T, D)` marginal `contributorTable` of the uniform contributor law obeys
(in the score form of `BR3Transport.transportScore`, as supplied by the accepted
`faithful_classical_bound`)

  `ℓ · transportScore + H(μ) ≤ ℓ (g + γ · dur + κ)`,

then, with contributors in a class of at most `N` atoms and the coarse cell
determined by the contributor and time up to `Λ` possibilities,

  `ℓ P ≤ log N + (3/2) log K + ℓ (g + γ · dur + κ) / 2 + (3/2) log Λ`.

With `dur = 2h` and `K = C ε^{-ξ} m` this is `P_J ≤ A_J + γ h + error`.
-/

open MeasureTheory Submission.Lib.BR3PacketFinite.Information Submission.Lib.BR3PacketCredit

namespace Submission.Lib.BR3PacketScore

variable {O D Z T C : Type*} [Fintype O] [Fintype D] [Fintype Z] [Fintype T] [Fintype C]
  [DecidableEq Z] [DecidableEq T] [DecidableEq C] [DecidableEq D]
  [MeasurableSpace O] [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace T]
  [MeasurableSpace C]
  [MeasurableSingletonClass O] [MeasurableSingletonClass D] [MeasurableSingletonClass Z]
  [MeasurableSingletonClass T] [MeasurableSingletonClass C]

/-- The uniform contributor law, extended from the coarsened endpoint law. -/
noncomputable def contributorLaw (p : O → D → ℝ) (ζ : O → Z) (cand : Z → Finset T)
    (x : (Z × D) × T) : ℝ :=
  uniformCandidateLaw (pairTable (coarsenTable ζ p)) Prod.fst cand x.1 x.2

/-- Its contributor/aperture marginal. -/
noncomputable def contributorTable (p : O → D → ℝ) (ζ : O → Z) (cand : Z → Finset T)
    (t : T) (d : D) : ℝ :=
  pushTable (contributorLaw p ζ cand) (fun x => (x.2, x.1.2)) (t, d)

/-- **Lemma 10.3, local transport bound (finite form).** -/
theorem packet_transport_growth_bound (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d)
    (hsum : ∑ o, ∑ d, p o d = 1) (m : O → ℝ) (hm : ∀ o, 0 ≤ m o)
    (hpos : ∀ o d, 0 < p o d → 0 < m o) (wt : D → ℝ)
    (ζ : O → Z) (cand : Z → Finset T) {K : ℝ} (hK : 0 < K)
    (hmass : ∀ o d, 0 < p o d →
      (cand (ζ o)).Nonempty ∧ coarsenMass ζ m (ζ o) ≤ K * (cand (ζ o)).card)
    (Ct : Z → C) (Dt : D → C) (htime : ∀ o d, 0 < p o d → Ct (ζ o) = Dt d)
    (cls : Finset T) {N : ℕ} (hN : cls.card ≤ N) (hcls : ∀ z, cand z ⊆ cls)
    (zlist : T → C → Finset Z) {Λ : ℕ} (hΛ : ∀ t c, (zlist t c).card ≤ Λ)
    (hz : ∀ o d t, 0 < p o d → t ∈ cand (ζ o) → ζ o ∈ zlist t (Ct (ζ o)))
    {e : ℝ} (he : 0 < e) (he1 : e < 1) {g γ dur κ : ℝ}
    (hPT : Real.log (1 / e) * Submission.Lib.BR3Transport.transportScore e wt
        (contributorTable p ζ cand) (fun t => ∑ d, contributorTable p ζ cand t d) Dt +
      Submission.Lib.BR3Transport.massEntropy (fun t => ∑ d, contributorTable p ζ cand t d) ≤
      Real.log (1 / e) * (g + γ * dur + κ)) :
    packetScoreNat p m wt (Real.log (1 / e)) ≤
      Real.log N + (3 / 2 : ℝ) * Real.log K +
        Real.log (1 / e) * (g + γ * dur + κ) / 2 + (3 / 2 : ℝ) * Real.log Λ := by
  set ℓ := Real.log (1 / e) with hℓdef
  have hchain := endpoint_contributor_bound p hp hsum m hm hpos wt ℓ ζ cand hK hmass Ct Dt htime
  set pZ := coarsenTable ζ p with hpZdef
  set pi : Z × D → ℝ := pairTable pZ with hpidef
  set ν : (Z × D) × T → ℝ := contributorLaw p ζ cand with hνdef
  have hνeq : (fun x : (Z × D) × T =>
      uniformCandidateLaw (pairTable (coarsenTable ζ p)) Prod.fst cand x.1 x.2) = ν := rfl
  rw [hνeq] at hchain
  -- facts about the extended law (as in `packet_trivial_growth_bound`)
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
    intro z d hz'
    by_contra hcon
    push Not at hcon
    have : pZ z d ≤ 0 := Finset.sum_nonpos fun o ho => hcon o (Finset.mem_filter.mp ho).2
    linarith
  have hne : ∀ x, 0 < pi x → (cand x.1).Nonempty := by
    intro x hx
    obtain ⟨o, ho, hpo⟩ := hsupp x.1 x.2 hx
    rw [← ho]
    exact (hmass o x.2 hpo).1
  obtain ⟨hnn, -, hνsum, havg, -⟩ := uniformCandidateLaw_spec pi Prod.fst cand hpi hpisum hne
  have hν : ∀ x, 0 ≤ ν x := fun x => hnn x.1 x.2
  have hνsum' : ∑ x, ν x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hνsum
  have hsuppν : ∀ x : (Z × D) × T, 0 < ν x →
      x.2 ∈ cand x.1.1 ∧ ∃ o, ζ o = x.1.1 ∧ 0 < p o x.1.2 := by
    intro x hx
    simp only [hνdef, contributorLaw, uniformCandidateLaw] at hx
    split_ifs at hx with hmem
    · refine ⟨hmem, hsupp x.1.1 x.1.2 ?_⟩
      by_contra hneg
      have h0 : pi x.1 = 0 := le_antisymm (not_lt.mp hneg) (hpi x.1)
      rw [hpidef] at h0
      rw [h0, zero_div] at hx
      exact lt_irrefl 0 hx
    · exact absurd hx (lt_irrefl 0)
  -- (i) the contributor entropy: at most `log N`
  have hHT : entropy (tableMeasure ν) (fun x => x.2) ≤ Real.log N := by
    have hlist := conditional_le_mean_log_lists ν hν hνsum' (fun x => x.2)
      (fun _ => ()) (fun _ => cls) (fun x hx => hcls _ (hsuppν x hx).1)
    have hconst : conditional (tableMeasure ν) (fun x : (Z × D) × T => x.2) (fun _ => ()) =
        entropy (tableMeasure ν) (fun x => x.2) := by
      unfold conditional
      have := tableMeasure_probability ν hν hνsum'
      have hinj := entropy_comp_injective (tableMeasure ν)
        (X := fun x : (Z × D) × T => x.2) Measurable.of_discrete (fun t : T => (t, ()))
        (fun _ _ h => congrArg Prod.fst h)
      rw [entropy_const (tableMeasure ν) (), sub_zero]
      exact hinj
    rw [hconst] at hlist
    refine hlist.trans ?_
    rw [← Finset.sum_mul, hνsum', one_mul]
    rcases Nat.eq_zero_or_pos cls.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)
  -- (ii) the coarse cell given contributor and time: at most `log Λ`
  have hHZ : conditional (tableMeasure ν) (fun x => x.1.1) (fun x => (x.2, Ct x.1.1)) ≤
      Real.log Λ := by
    have hlist := conditional_le_mean_log_lists ν hν hνsum' (fun x => x.1.1)
      (fun x => (x.2, Ct x.1.1)) (fun tc => zlist tc.1 tc.2) (by
        intro x hx
        obtain ⟨hmem, o, ho, hpo⟩ := hsuppν x hx
        have := hz o x.1.2 x.2 hpo (ho ▸ hmem)
        rwa [ho] at this)
    refine hlist.trans ?_
    calc
      _ ≤ ∑ x : (Z × D) × T, ν x * Real.log Λ := by
        apply Finset.sum_le_sum
        intro x _
        rcases (hν x).eq_or_lt with h0 | hx
        · rw [← h0, zero_mul, zero_mul]
        · obtain ⟨hmem, o, ho, hpo⟩ := hsuppν x hx
          have hzmem : x.1.1 ∈ zlist x.2 (Ct x.1.1) := by
            have := hz o x.1.2 x.2 hpo (ho ▸ hmem)
            rwa [ho] at this
          have hcpos : (0 : ℝ) < (zlist x.2 (Ct x.1.1)).card :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hzmem⟩)
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log hcpos (by exact_mod_cast hΛ x.2 (Ct x.1.1))) (hν x)
      _ = Real.log Λ := by rw [← Finset.sum_mul, hνsum', one_mul]
  -- (iii) move the contributor/aperture entropies to the pushed table
  set φ : (Z × D) × T → T × D := fun x => (x.2, x.1.2) with hφdef
  set q : T → D → ℝ := contributorTable p ζ cand with hqdef
  have hpush : pushTable ν φ = pairTable q := by
    funext y
    rfl
  have hq_nn : ∀ t d, 0 ≤ q t d := fun t d => pushTable_nonneg hν φ (t, d)
  have hq_sum : ∑ t, ∑ d, q t d = 1 := by
    have h := pushTable_sum ν φ
    rw [Fintype.sum_prod_type] at h
    show ∑ t, ∑ d, pushTable ν φ (t, d) = 1
    rw [h, hνsum']
  have hTD : conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1.2) =
      conditional (tableMeasure (pairTable q)) (fun y : T × D => y.1) (fun y => y.2) := by
    rw [← hpush]
    exact conditional_comp_push ν hν φ (fun y : T × D => y.1) (fun y => y.2)
      Measurable.of_discrete Measurable.of_discrete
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
        obtain ⟨-, o, ho, hpo⟩ := hsuppν x hpos'
        exact hx (ho ▸ htime o x.1.2 hpo)
    · rfl
  have hCT : conditional (tableMeasure ν) (fun x => Ct x.1.1) (fun x => x.2) =
      conditional (tableMeasure (pairTable q)) (fun y : T × D => Dt y.2) (fun y => y.1) := by
    rw [conditional_congr_ae (tableMeasure ν) hCD (Filter.EventuallyEq.refl _ _), ← hpush]
    exact conditional_comp_push ν hν φ (fun y : T × D => Dt y.2) (fun y => y.1)
      Measurable.of_discrete Measurable.of_discrete
  -- (iv) the weight term agrees on the pushed table
  have hWq : ∑ t, ∑ d, q t d * wt d = ∑ o, ∑ d, p o d * wt d := by
    have h1 : ∑ t, ∑ d, q t d * wt d = ∑ x, ν x * wt x.1.2 := by
      rw [← Fintype.sum_prod_type (f := fun y : T × D => q y.1 y.2 * wt y.2)]
      show ∑ y, pushTable ν φ y * wt y.2 = _
      unfold pushTable
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_ite_eq]
      simp [hφdef]
    rw [h1, Fintype.sum_prod_type]
    show ∑ x, ∑ y, uniformCandidateLaw pi Prod.fst cand x y * (fun o : Z × D => wt o.2) x = _
    rw [havg (fun y : Z × D => wt y.2), Fintype.sum_prod_type]
    exact (sum_table_mul_comp ζ p (fun _ d => wt d)).symm
  -- (v) the transport score in entropy form
  have hbridge := transportScore_eq_entropy q hq_nn hq_sum (fun t => ∑ d, q t d)
    (fun _ => rfl) Dt wt he he1
  rw [← hTD, ← hCT, hWq] at hbridge
  linarith

end Submission.Lib.BR3PacketScore
