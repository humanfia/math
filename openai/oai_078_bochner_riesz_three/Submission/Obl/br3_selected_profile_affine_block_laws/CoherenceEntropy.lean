/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoherenceEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o103, branch x0376, commit97b66f5.
Source: Submission/Obl/br3_critical_aspect_plane_certificate/CoherenceEntropy.lean.
Written in this workspace by x0376; relocated to o134 by x0483.
-/

import Submission.Obl.br3_isotropic_uniform_rate_gap.Star
import Submission.Lib.BR3PacketPreparation.Prediction

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology

/-- A short conditional list may fail on a small exceptional event. Its
entropy cost is one binary tag, the list cost, and the exceptional mass
times the logarithm of the full child alphabet. The parent alphabet is
unrestricted. -/
theorem conditional_entropy_le_list_error {Ω X Y : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq X] [DecidableEq Y]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (child : Ω → X) (parent : Ω → Y) (bad : Ω → Bool)
    (list : Y → Finset X) (C : ℕ) (hC : 1 ≤ C)
    (hcard : ∀ y, (list y).card ≤ C)
    (hlist : ∀ ω, 0 < p ω → bad ω = false → child ω ∈ list (parent ω)) :
    Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt p child parent ≤
      Real.log 2 + Real.log C +
        (∑ ω, if bad ω then p ω else 0) * Real.log (Fintype.card X) := by
  classical
  let flagParent := fun ω => (bad ω, parent ω)
  let cost := fun q : Bool × Y => if q.1 then (Fintype.card X : ℝ) else (C : ℝ)
  have hcount (ω : Ω) (_hω : 0 < p ω) :
      ((((univ.filter fun v => 0 < p v ∧ flagParent v = flagParent ω).image child).card : ℝ)) ≤
        cost (flagParent ω) := by
    cases hb : bad ω with
    | false =>
        have hs : (univ.filter fun v => 0 < p v ∧ flagParent v = flagParent ω).image child ⊆
            list (parent ω) := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
          have hpos := (mem_filter.mp hv).2.1
          have hpair := (mem_filter.mp hv).2.2
          have hbad : bad v = false := (congrArg Prod.fst hpair).trans hb
          have hparent : parent v = parent ω := congrArg Prod.snd hpair
          simpa only [hparent] using hlist v hpos hbad
        simpa only [cost, flagParent, hb, Bool.false_eq_true, ↓reduceIte] using
          (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans (hcard _))
    | true =>
        simpa only [cost, flagParent, hb, ↓reduceIte, card_univ] using
          (Nat.cast_le (α := ℝ)).mpr
            (card_le_card (subset_univ
              ((univ.filter fun v => 0 < p v ∧ flagParent v = flagParent ω).image child)))
  have hweighted :=
    Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt_le_sum_log_card
      hp child flagParent cost hcount
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast hC)
  have hpoint (ω : Ω) :
      p ω * Real.log (cost (flagParent ω)) ≤
        p ω * Real.log C + (if bad ω then p ω else 0) * Real.log (Fintype.card X) := by
    cases hb : bad ω <;> simp only [cost, flagParent, hb, ↓reduceIte]
    · simp
    · nlinarith [mul_nonneg (hp ω) hlogC]
  have hremain :
      Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt p child flagParent ≤
        Real.log C + (∑ ω, if bad ω then p ω else 0) * Real.log (Fintype.card X) := by
    apply hweighted.trans
    have hs := sum_le_sum (s := univ) (fun ω _ => hpoint ω)
    simpa only [sum_add_distrib, ← sum_mul, hp1, one_mul] using hs
  have hflag :=
    Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.ent_le_log_of_card hp hp1 bad
      (N := 2) (by
        have hc := card_le_card
          (subset_univ ((univ.filter fun ω => 0 < p ω).image bad))
        simpa only [card_univ, Fintype.card_bool, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ)).mpr hc)
  have hconditional :=
    Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt_le_ent hp hp1 bad parent
  have hcompare :=
    Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt_sub_condEnt_le
      hp hp1 parent flagParent child
  have htag : Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt p flagParent parent =
      Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt p bad parent := by
    unfold Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt
    congr 1
    apply Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.ent_congr
    intro ω v
    simp [flagParent, Prod.mk.injEq]
  rw [htag] at hcompare
  linarith

/-- A bounded-neighbor orientation list covering asymptotically all the
mass gives zero normalized conditional entropy, even when the orientation
alphabet grows exponentially in the logarithmic precision. -/
theorem conditional_entropy_tendsto_zero_of_lists
    {Ω X Y : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] [∀ n, DecidableEq (Y n)]
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (child : ∀ n, Ω n → X n) (parent : ∀ n, Ω n → Y n)
    (bad : ∀ n, Ω n → Bool) (list : ∀ n, Y n → Finset (X n))
    (C : ℕ) (hC : 1 ≤ C) (hcard : ∀ n y, (list n y).card ≤ C)
    (hlist : ∀ n ω, 0 < p n ω → bad n ω = false → child n ω ∈ list n (parent n ω))
    (precision : ℕ → ℝ) (hprec : ∀ n, 0 < precision n)
    (hprec_lim : Tendsto precision atTop atTop) (A : ℝ)
    (halphabet : ∀ n, Real.log (Fintype.card (X n)) ≤ A * precision n)
    (hbad : Tendsto (fun n => ∑ ω, if bad n ω then p n ω else 0) atTop (𝓝 0)) :
    Tendsto (fun n =>
      Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt
        (p n) (child n) (parent n) / precision n) atTop (𝓝 0) := by
  have hnonneg (n : ℕ) : 0 ≤ ∑ ω, if bad n ω then p n ω else 0 := by
    apply sum_nonneg
    intro ω _
    split_ifs
    · exact hp n ω
    · exact le_rfl
  have hupper (n : ℕ) :
      Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt
          (p n) (child n) (parent n) / precision n ≤
        (Real.log 2 + Real.log C) / precision n +
          (∑ ω, if bad n ω then p n ω else 0) * A := by
    have hfano := conditional_entropy_le_list_error (p n) (hp n) (hp1 n)
      (child n) (parent n) (bad n) (list n) C hC (hcard n) (hlist n)
    have hdiv := div_le_div_of_nonneg_right hfano (hprec n).le
    have hcap := (div_le_iff₀ (hprec n)).mpr (halphabet n)
    have hmul := mul_le_mul_of_nonneg_left hcap (hnonneg n)
    calc
      _ ≤ (Real.log 2 + Real.log C +
          (∑ ω, if bad n ω then p n ω else 0) *
            Real.log (Fintype.card (X n))) / precision n := hdiv
      _ = (Real.log 2 + Real.log C) / precision n +
          (∑ ω, if bad n ω then p n ω else 0) *
            (Real.log (Fintype.card (X n)) / precision n) := by ring
      _ ≤ _ := add_le_add le_rfl hmul
  have hlim : Tendsto (fun n =>
      (Real.log 2 + Real.log C) / precision n +
        (∑ ω, if bad n ω then p n ω else 0) * A) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds.div_atTop hprec_lim).add (hbad.mul tendsto_const_nhds)
  apply squeeze_zero _ hupper hlim
  intro n
  exact div_nonneg
    (Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt_nonneg (hp n) _ _) (hprec n).le

/-- Conditional near-agreement of two copies forces zero normalized
conditional entropy when each neighborhood has bounded size. All tables,
base alphabets and orientation alphabets may vary with precision. -/
theorem conditional_entropy_tendsto_zero_of_copy_agreement
    {I X : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (X n)]
    [∀ n, Nonempty (X n)] [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (X n)]
    (p : ∀ n, I n → X n → ℝ) (hp : ∀ n i x, 0 ≤ p n i x)
    (hp1 : ∀ n, ∑ i, ∑ x, p n i x = 1)
    (near : ∀ n, X n → X n → Prop) [∀ n, DecidableRel (near n)]
    (C : ℕ) (hC : 1 ≤ C)
    (hdegree : ∀ n x, (univ.filter (near n x)).card ≤ C)
    (precision : ℕ → ℝ) (hprec : ∀ n, 0 < precision n)
    (hprec_lim : Tendsto precision atTop atTop) (A : ℝ)
    (halphabet : ∀ n, Real.log (Fintype.card (X n)) ≤ A * precision n)
    (hcopies : Tendsto (fun n => ∑ i, ∑ x, ∑ y,
      if near n x y then p n i x * p n i y / (∑ z, p n i z) else 0)
      atTop (𝓝 1)) :
    Tendsto (fun n => Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.condEnt
      (fun q : I n × X n => p n q.1 q.2) Prod.snd Prod.fst / precision n)
      atTop (𝓝 0) := by
  classical
  have hprediction (n : ℕ) :=
    Submission.Lib.BR3PacketPreparation.exists_predictor_of_conditional_copies
      (p n) (hp n) (near n)
  choose predict hpredict using hprediction
  let bad := fun n (q : I n × X n) => if near n (predict n q.1) q.2 then false else true
  let list := fun n i => univ.filter (near n (predict n i))
  have hmass (n : ℕ) :
      (∑ i, ∑ x, if near n (predict n i) x then p n i x else 0) +
        (∑ q : I n × X n, if bad n q then p n q.1 q.2 else 0) = 1 := by
    calc
      _ = ∑ i, ∑ x, p n i x := by
        rw [Fintype.sum_prod_type, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        by_cases hnear : near n (predict n i) x <;> simp [bad, hnear]
      _ = 1 := hp1 n
  have hbad_nonneg (n : ℕ) :
      0 ≤ ∑ q : I n × X n, if bad n q then p n q.1 q.2 else 0 := by
    apply sum_nonneg
    intro q _
    split_ifs
    · exact hp n _ _
    · exact le_rfl
  have hbad_bound (n : ℕ) :
      (∑ q : I n × X n, if bad n q then p n q.1 q.2 else 0) ≤
        1 - (∑ i, ∑ x, ∑ y,
          if near n x y then p n i x * p n i y / (∑ z, p n i z) else 0) := by
    linarith [hmass n, hpredict n]
  have hbad : Tendsto (fun n =>
      ∑ q : I n × X n, if bad n q then p n q.1 q.2 else 0) atTop (𝓝 0) := by
    apply squeeze_zero hbad_nonneg hbad_bound
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hcopies
  apply conditional_entropy_tendsto_zero_of_lists
    (fun n (q : I n × X n) => p n q.1 q.2)
    (fun n q => hp n q.1 q.2) (fun n => by simpa only [Fintype.sum_prod_type] using hp1 n)
    (fun _ => Prod.snd) (fun _ => Prod.fst) bad list C hC
    (fun n i => hdegree n (predict n i)) _ precision hprec hprec_lim A halphabet hbad
  intro n q _ hfalse
  dsimp only [list]
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  by_contra hnot
  simp [bad, hnot] at hfalse

end Submission.Obl.br3_selected_profile_affine_block_laws
