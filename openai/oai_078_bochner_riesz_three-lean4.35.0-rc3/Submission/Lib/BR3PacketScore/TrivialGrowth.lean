/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketScore.ContributorChain
import Submission.Lib.BR3PacketScore.ListBound

/-!
# The conditional endpoint bound of Proposition 9.6 (finite form)

Insert the cap counts into the contributor chain.  With contributors in a class
of at most `N` atoms, the contributors compatible with an aperture label `d`
in a list of normalized size `log # ≤ ℓ (g - w(d)) + e` (the cap-count bound of
Lemma 9.4), at most `M` time values, and the coarse cell `Z` determined by the
contributor and the time up to `Λ` possibilities,

  `ℓ P_t ≤ log N + (3/2) log K + ℓ g / 2 + e / 2 + log M + (3/2) log Λ`.

The aperture weights cancel exactly: `½ (H(T|D) + ℓ 𝔼 w) ≤ ½ (ℓ g + e)`.  With
`K = C ε^{-ξ} m`, this is `P_t ≤ A_J + t + error` of the proof of Prop 9.6, and
the same estimate (with the positive-transport bound replacing the time count)
is the core of Lemma 10.3.
-/

open MeasureTheory Submission.Lib.BR3PacketFinite.Information Submission.Lib.BR3PacketCredit

namespace Submission.Lib.BR3PacketScore

variable {O D Z T C : Type*} [Fintype O] [Fintype D] [Fintype Z] [Fintype T] [Fintype C]
  [DecidableEq Z] [DecidableEq T] [DecidableEq C] [DecidableEq D]
  [MeasurableSpace O] [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace T]
  [MeasurableSpace C]
  [MeasurableSingletonClass O] [MeasurableSingletonClass D] [MeasurableSingletonClass Z]
  [MeasurableSingletonClass T] [MeasurableSingletonClass C]

/-- **Prop 9.6, conditional endpoint bound (finite form).** -/
theorem packet_trivial_growth_bound (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d)
    (hsum : ∑ o, ∑ d, p o d = 1) (m : O → ℝ) (hm : ∀ o, 0 ≤ m o)
    (hpos : ∀ o d, 0 < p o d → 0 < m o) (wt : D → ℝ) (ℓ : ℝ)
    (ζ : O → Z) (cand : Z → Finset T) {K : ℝ} (hK : 0 < K)
    (hmass : ∀ o d, 0 < p o d →
      (cand (ζ o)).Nonempty ∧ coarsenMass ζ m (ζ o) ≤ K * (cand (ζ o)).card)
    (Ct : Z → C) (Dt : D → C) (htime : ∀ o d, 0 < p o d → Ct (ζ o) = Dt d)
    -- the class of contributors
    (cls : Finset T) {N : ℕ} (hN : cls.card ≤ N) (hcls : ∀ z, cand z ⊆ cls)
    -- cap counts for the aperture labels
    (capList : D → Finset T) {g e : ℝ}
    (hcap : ∀ o d, 0 < p o d → cand (ζ o) ⊆ capList d)
    (hcapcard : ∀ o d, 0 < p o d → Real.log ((capList d).card : ℝ) ≤ ℓ * (g - wt d) + e)
    -- the time values
    (times : Finset C) {M : ℕ} (hM : times.card ≤ M) (htimes : ∀ z, Ct z ∈ times)
    -- the coarse cell from the contributor and the time
    (zlist : T → C → Finset Z) {Λ : ℕ} (hΛ : ∀ t c, (zlist t c).card ≤ Λ)
    (hz : ∀ o d t, 0 < p o d → t ∈ cand (ζ o) → ζ o ∈ zlist t (Ct (ζ o))) :
    packetScoreNat p m wt ℓ ≤
      Real.log N + (3 / 2 : ℝ) * Real.log K + ℓ * g / 2 + e / 2 + Real.log M +
        (3 / 2 : ℝ) * Real.log Λ := by
  have hchain := endpoint_contributor_bound p hp hsum m hm hpos wt ℓ ζ cand hK hmass Ct Dt htime
  set pZ := coarsenTable ζ p with hpZdef
  set pi : Z × D → ℝ := pairTable pZ with hpidef
  set ν : (Z × D) × T → ℝ :=
    fun x => uniformCandidateLaw pi Prod.fst cand x.1 x.2 with hνdef
  -- facts about the extended law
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
    simp only [hνdef, uniformCandidateLaw] at hx
    split_ifs at hx with hmem
    · refine ⟨hmem, hsupp x.1.1 x.1.2 ?_⟩
      by_contra hneg
      have h0 : pi x.1 = 0 := le_antisymm (not_lt.mp hneg) (hpi x.1)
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
  -- (ii) the cap counts: `H(T|D) ≤ ℓ g + e - ℓ 𝔼 w`
  have hHTD : conditional (tableMeasure ν) (fun x => x.2) (fun x => x.1.2) ≤
      ℓ * g + e - ℓ * ∑ o, ∑ d, p o d * wt d := by
    have hlist := conditional_le_mean_log_lists ν hν hνsum' (fun x => x.2)
      (fun x => x.1.2) capList (by
        intro x hx
        obtain ⟨hmem, o, ho, hpo⟩ := hsuppν x hx
        exact hcap o x.1.2 hpo (ho ▸ hmem))
    refine hlist.trans ?_
    have hw : ∑ x, ν x * wt x.1.2 = ∑ o, ∑ d, p o d * wt d := by
      rw [Fintype.sum_prod_type]
      rw [havg (fun y : Z × D => wt y.2)]
      rw [Fintype.sum_prod_type]
      exact (sum_table_mul_comp ζ p (fun _ d => wt d)).symm
    calc
      _ ≤ ∑ x, ν x * (ℓ * (g - wt x.1.2) + e) := by
        apply Finset.sum_le_sum
        intro x _
        rcases (hν x).eq_or_lt with h0 | hx
        · rw [← h0, zero_mul, zero_mul]
        · obtain ⟨-, o, -, hpo⟩ := hsuppν x hx
          exact mul_le_mul_of_nonneg_left (hcapcard o x.1.2 hpo) (hν x)
      _ = ℓ * g + e - ℓ * ∑ x, ν x * wt x.1.2 := by
        have : ∀ x : (Z × D) × T, ν x * (ℓ * (g - wt x.1.2) + e) =
            ν x * (ℓ * g + e) - ℓ * (ν x * wt x.1.2) := fun x => by ring
        rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_sub_distrib,
          ← Finset.sum_mul, hνsum', one_mul, ← Finset.mul_sum]
      _ = _ := by rw [hw]
  -- (iii) the time entropy: at most `log M`
  have hHC : conditional (tableMeasure ν) (fun x => Ct x.1.1) (fun x => x.2) ≤ Real.log M := by
    have hlist := conditional_le_mean_log_lists ν hν hνsum' (fun x => Ct x.1.1)
      (fun x => x.2) (fun _ => times) (fun x _ => htimes _)
    refine hlist.trans ?_
    rw [← Finset.sum_mul, hνsum', one_mul]
    rcases Nat.eq_zero_or_pos times.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg M
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hM)
  -- (iv) the coarse cell given contributor and time: at most `log Λ`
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
  linarith

end Submission.Lib.BR3PacketScore
