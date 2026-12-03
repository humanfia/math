import Submission.Obl.br3_isotropic_uniform_rate_gap.Tables
import Submission.Obl.br3_isotropic_uniform_rate_gap.FixedRate

/-!
# Tables, universality at one precision, and parts of near-saturated tables

`ZeroTable ε γ h p V A₀ c r z w` collects the hypotheses of the frozen estimate at
aspect zero.  `UnivAt γ β κ e` is the universal bound at precision `e` for every
finite table of one common shape `(B, A)`, duration `t ∈ [1/2, 1]` and horizon `1`,
with an arbitrary finite column type.  It follows from the universal rate `β`
(`univAt_of_uniform`).  A part of a near-saturated table of non-negligible mass is
again near-saturated (`near_saturated_part`).
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport Submission.Obl.br3_fixed_shape_cap_standardization
open Obs

/-- The law of a table with an arbitrary finite column type. -/
def lawOf {n : ℕ} {ι : Type*} (p : Fin n → ι → ℝ) : Fin n × ι → ℝ := fun x => p x.1 x.2

/-- The score `2 H(C | T) - I(T ; J)` of a table. -/
noncomputable def tabScore {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Fin n → ι → ℝ) (c : ι → ℝ) : ℝ :=
  score (lawOf p) Prod.fst Prod.snd (fun x => c x.2)

/-- The hypotheses of the frozen estimate at aspect zero, with `μ` the row sums. -/
def ZeroTable {n m : ℕ} (ε γ h : ℝ) (p : Fin n → Fin m → ℝ) (V A₀ : Fin n → ℂ)
    (c : Fin m → ℝ) (r z w : Fin m → ℂ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∑ i, ∑ j, p i j) = 1 ∧ (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) ∧
    (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) ∧ (∀ j k, c j ≠ c k → ε ≤ |c j - c k|) ∧
    (∀ i j, 0 < p i j → InRectangle (V i) (z j) (r j) 1 1 ∧
      InRectangle (A₀ i + c j • V i) (w j) (r j) ε ε) ∧
    CapMassBound ε γ 1 (fun i => ∑ j, p i j) V A₀ h

/-- The universal bound at precision `e`, for one common shape `(B, A)`, durations
`1/2 ≤ t ≤ 1` and horizon `1`, for tables with any finite column type. -/
def UnivAt (γ β κ e : ℝ) : Prop :=
  ∀ t B A : ℝ, 1 / 2 ≤ t → t ≤ 1 → 0 ≤ B → B ≤ A → A + t ≤ 1 →
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (p : Fin n → ι → ℝ) (V A₀ : Fin n → ℂ)
    (c : ι → ℝ) (r z w : ι → ℂ) (h : ℝ),
    (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
    (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
    (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) →
    (∀ i j, 0 < p i j → InRectangle (V i) (z j) (r j) (e ^ B) (e ^ A) ∧
      InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (B + t)) (e ^ (A + t))) →
    CapMassBound e γ 1 (fun i => ∑ j, p i j) V A₀ h →
    (1 + γ) * B + (1 - γ) * A + tabScore p c / Real.log (1 / e) ≤ h + β * t + κ

/-- The frozen logarithmic sum of a `Fin`-indexed table is minus its score. -/
theorem logTransport_eq_neg_tabScore {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (μ : Fin n → ℝ) (ν : Fin m → ℝ) (c : Fin m → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j) :
    logTransport p μ ν c = -tabScore p c := by
  have h := frozen_score_sum_eq p μ ν c hp hrow hcol
  have e1 : logTransport p μ ν c = ∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
      2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i)) := rfl
  have e : lawOf p = tableLaw p := rfl
  rw [e1, h]
  simp only [tabScore, score, e]
  ring

/-- Relabeling the columns by a bijection does not change the score. -/
theorem tabScore_equiv {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (E : κ ≃ ι) (p : Fin n → ι → ℝ) (c : ι → ℝ) :
    tabScore (fun i k => p i (E k)) (fun k => c (E k)) = tabScore p c := by
  classical
  let F : Fin n × κ ≃ Fin n × ι := Equiv.prodCongr (Equiv.refl _) E
  have hpush : lawOf p = push (lawOf fun i k => p i (E k)) F := by
    funext x
    have hs : (∑ y : Fin n × κ, if F y = x then lawOf p (F y) else 0) =
        ∑ x' : Fin n × ι, if x' = x then lawOf p x' else 0 :=
      F.sum_comp (fun x' => if x' = x then lawOf p x' else 0)
    rw [sum_ite_eq'] at hs
    simp only [mem_univ, ite_true] at hs
    rw [← hs]
    rfl
  unfold tabScore
  rw [hpush, score_push]
  have h1 : ent (lawOf fun i k => p i (E k)) (fun ω => (F ω).2) =
      ent (lawOf fun i k => p i (E k)) Prod.snd :=
    ent_congr _ _ _ fun ω ω' => by simp [F]
  have h2 : ent (lawOf fun i k => p i (E k)) (fun ω => ((F ω).1, (F ω).2)) =
      ent (lawOf fun i k => p i (E k)) (fun ω => (ω.1, ω.2)) :=
    ent_congr _ _ _ fun ω ω' => by simp [F, Prod.ext_iff]
  have h3 : ent (lawOf fun i k => p i (E k)) (fun ω => (F ω).1) =
      ent (lawOf fun i k => p i (E k)) Prod.fst := rfl
  unfold score mutInf condEnt
  rw [h1, h2]
  rfl

/-- Universality at every small precision, from the universal rate. -/
theorem univAt_of_uniform {γ β κ : ℝ} (H : ∀ E : ℝ, 0 ≤ E → UniformRate γ β E)
    (hκ : 0 < κ) : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → UnivAt γ β κ e := by
  obtain ⟨e₀, he₀, He⟩ := fixed_rate_uniform (τ := 1 / 2) (K := 1) H hκ
    (by norm_num) (by norm_num)
  refine ⟨e₀, he₀, ?_⟩
  intro e he he₀' t B A ht ht1 hB hBA hAt n ι _ _ p V A₀ c r z w h hp hprob hc hsep hcompat
    hroot
  classical
  let E := (Fintype.equivFin ι).symm
  let p' : Fin n → Fin (Fintype.card ι) → ℝ := fun i k => p i (E k)
  have hrow' : ∀ i, (∑ k, p' i k) = ∑ j, p i j := fun i => E.sum_comp (p i)
  have hroot' : CapMassBound e γ 1 (fun i => ∑ k, p' i k) V A₀ h := by
    have : (fun i => ∑ k, p' i k) = fun i => ∑ j, p i j := funext hrow'
    rw [this]
    exact hroot
  have hb := He e he he₀' t 1 ht ht1 le_rfl B A hB hBA hAt n (Fintype.card ι) p'
    (fun i => ∑ k, p' i k) (fun k => ∑ i, p' i k) V A₀ (fun k => c (E k))
    (fun k => r (E k)) (fun k => z (E k)) (fun k => w (E k)) h
    (fun i k => hp i (E k))
    (by
      rw [← hprob]
      exact sum_congr rfl fun i _ => hrow' i)
    (fun i => rfl) (fun k => rfl) (fun k => hc (E k))
    (fun k k' hkk => hsep (E k) (E k') hkk)
    (fun i k hik => hcompat i (E k) hik) hroot'
  rw [logTransport_eq_neg_tabScore p' _ _ _ (fun i k => hp i (E k)) (fun i => rfl)
    (fun k => rfl)] at hb
  have hs : tabScore p' (fun k => c (E k)) = tabScore p c := tabScore_equiv E p c
  rw [hs] at hb
  have : -tabScore p c / Real.log (1 / e) = -(tabScore p c / Real.log (1 / e)) := neg_div _ _
  linarith

/-- A zero-aspect table obeys the universal bound at aspect zero. -/
theorem zero_univ {γ β κ ε h : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ} {V A₀ : Fin n → ℂ}
    {c : Fin m → ℝ} {r z w : Fin m → ℂ} (hε : 0 < ε)
    (hT : ZeroTable ε γ h p V A₀ c r z w) (hU : UnivAt γ β κ ε) :
    tabScore p c / Real.log (1 / ε) ≤ h + β + κ := by
  obtain ⟨hp, hprob, -, hc, hsep, hcompat, hroot⟩ := hT
  have h0 : ε ^ (0 : ℝ) = 1 := Real.rpow_zero ε
  have h1 : ε ^ ((0 : ℝ) + 1) = ε := by rw [zero_add, Real.rpow_one]
  have hb := hU 1 0 0 (by norm_num) le_rfl le_rfl le_rfl (by norm_num) n (Fin m) p V A₀ c
    r z w h hp hprob hc (fun j k hjk => by rw [Real.rpow_one]; exact hsep j k hjk)
    (fun i j hij => by rw [h0, h1]; exact hcompat i j hij) hroot
  linarith

end Submission.Obl.br3_isotropic_uniform_rate_gap

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport Submission.Obl.br3_fixed_shape_cap_standardization
open Obs

/-- The conditional table on the fiber `Z = z` of a label. -/
noncomputable def partTable {n m : ℕ} {ζ : Type*} [DecidableEq ζ] (p : Fin n → Fin m → ℝ)
    (Z : Fin n × Fin m → ζ) (z : ζ) : Fin n → Fin m → ℝ :=
  fun i j => condLaw (lawOf p) Z z (i, j)

theorem lawOf_partTable {n m : ℕ} {ζ : Type*} [DecidableEq ζ] (p : Fin n → Fin m → ℝ)
    (Z : Fin n × Fin m → ζ) (z : ζ) :
    lawOf (partTable p Z z) = condLaw (lawOf p) Z z := rfl

/-- Dividing a power of `ε` by a mass is a shift of the cap level. -/
theorem rpow_sub_log_div {ε W h m : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m) :
    ε ^ (W - (h + Real.log (1 / m) / Real.log (1 / ε))) = ε ^ (W - h) / m := by
  have hl : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hle : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hlm : Real.log (1 / m) = -Real.log m := by rw [one_div, Real.log_inv]
  have hlog : Real.log ε ≠ 0 := by
    have := Real.log_neg hε hε1
    linarith
  have key : ε ^ (-(Real.log (1 / m) / Real.log (1 / ε))) = m⁻¹ := by
    rw [Real.rpow_def_of_pos hε]
    have e : Real.log ε * -(Real.log (1 / m) / Real.log (1 / ε)) = Real.log m⁻¹ := by
      rw [hle, hlm, Real.log_inv]
      field_simp
    rw [e, Real.exp_log (inv_pos.mpr hm)]
  have hx : W - (h + Real.log (1 / m) / Real.log (1 / ε)) =
      (W - h) + -(Real.log (1 / m) / Real.log (1 / ε)) := by ring
  rw [hx, Real.rpow_add hε, key, div_eq_mul_inv]

/-- A part of a zero-aspect table of positive mass is a zero-aspect table whose cap level
is shifted by the logarithm of the inverse mass. -/
theorem partTable_zero {γ ε h : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ} {V A₀ : Fin n → ℂ}
    {c : Fin m → ℝ} {r z w : Fin m → ℂ} {ζ : Type*} [DecidableEq ζ]
    (hε : 0 < ε) (hε1 : ε < 1) (hT : ZeroTable ε γ h p V A₀ c r z w)
    (Z : Fin n × Fin m → ζ) (zz : ζ) (hm : 0 < fiberMass (lawOf p) Z zz) :
    ZeroTable ε γ (h + Real.log (1 / fiberMass (lawOf p) Z zz) / Real.log (1 / ε))
      (partTable p Z zz) V A₀ c r z w := by
  obtain ⟨hp, hprob, hnorm, hc, hsep, hcompat, hroot⟩ := hT
  set M := fiberMass (lawOf p) Z zz with hM
  have hP : ∀ x, 0 ≤ lawOf p x := fun x => hp x.1 x.2
  have hq : ∀ i j, 0 ≤ partTable p Z zz i j := fun i j => condLaw_nonneg hP Z zz (i, j)
  have hle : ∀ i j, partTable p Z zz i j ≤ p i j / M := by
    intro i j
    unfold partTable condLaw
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hp i j) hm.le
  refine ⟨hq, ?_, hnorm, hc, hsep, ?_, ?_⟩
  · have h1 := sum_condLaw (P := lawOf p) Z hm.ne'
    rw [← h1, Fintype.sum_prod_type]
    rfl
  · intro i j hij
    apply hcompat i j
    unfold partTable condLaw at hij
    split_ifs at hij
    · exact (div_pos_iff_of_pos_right hm).mp hij
    · exact absurd hij (lt_irrefl 0)
  · intro B A R Z' W hB hBA hA hR
    rw [rpow_sub_log_div hε hε1 hm]
    have h0 := hroot B A R Z' W hB hBA hA hR
    calc
      (∑ i ∈ univ.filter (fun i =>
          |((V i - Z') * R).re| ≤ ε ^ B ∧ |((V i - Z') * R).im| ≤ ε ^ A ∧
          |((A₀ i - W) * R).re| ≤ ε ^ B ∧ |((A₀ i - W) * R).im| ≤ ε ^ A),
          ∑ j, partTable p Z zz i j)
          ≤ ∑ i ∈ univ.filter (fun i =>
          |((V i - Z') * R).re| ≤ ε ^ B ∧ |((V i - Z') * R).im| ≤ ε ^ A ∧
          |((A₀ i - W) * R).re| ≤ ε ^ B ∧ |((A₀ i - W) * R).im| ≤ ε ^ A),
          (∑ j, p i j) / M := by
            apply sum_le_sum
            intro i _
            rw [sum_div]
            exact sum_le_sum fun j _ => hle i j
      _ = (∑ i ∈ univ.filter (fun i =>
          |((V i - Z') * R).re| ≤ ε ^ B ∧ |((V i - Z') * R).im| ≤ ε ^ A ∧
          |((A₀ i - W) * R).re| ≤ ε ^ B ∧ |((A₀ i - W) * R).im| ≤ ε ^ A),
          ∑ j, p i j) / M := by rw [sum_div]
      _ ≤ ε ^ ((1 + γ) * B + (1 - γ) * A - h) / M :=
          div_le_div_of_nonneg_right h0 hm.le

theorem mul_log_inv_le_one {m : ℝ} (hm : 0 < m) : m * Real.log (1 / m) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hm)
  have h2 : m * Real.log (1 / m) ≤ m * (1 / m - 1) := mul_le_mul_of_nonneg_left h hm.le
  have h3 : m * (1 / m - 1) = 1 - m := by field_simp
  linarith

/-- A part of non-negligible mass of a near-saturated zero-aspect table is again
near-saturated. -/
theorem near_saturated_part {γ β κ ε h D : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ}
    {V A₀ : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (hε : 0 < ε) (hε1 : ε < 1) (hT : ZeroTable ε γ h p V A₀ c r z w)
    (hU : UnivAt γ β κ ε) (hS : (h + β - D) * Real.log (1 / ε) ≤ tabScore p c)
    (Z : Fin n × Fin m → Bool) (hm : 0 < fiberMass (lawOf p) Z true) :
    (h + β + κ) * Real.log (1 / ε) -
        ((D + κ) * Real.log (1 / ε) + 4) / fiberMass (lawOf p) Z true ≤
      tabScore (partTable p Z true) c := by
  classical
  have hl : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hP : ∀ x, 0 ≤ lawOf p x := fun x => hT.1 x.1 x.2
  have hP1 : ∑ x, lawOf p x = 1 := by
    rw [Fintype.sum_prod_type]; exact hT.2.1
  set P := lawOf p with hPdef
  set m₁ := fiberMass P Z true with hm₁
  set m₀ := fiberMass P Z false with hm₀
  have hsum01 : m₀ + m₁ = 1 := by
    have h := sum_fiberMass P Z
    rw [hP1] at h
    rw [← h]
    have hsub : univ.image Z ⊆ univ := subset_univ _
    rw [sum_subset hsub]
    · simp [hm₀, hm₁, add_comm]
    · intro x _ hx
      unfold fiberMass
      apply sum_eq_zero
      intro ω _
      split_ifs with h'
      · exact absurd (mem_image_of_mem Z (mem_univ ω)) (h' ▸ hx)
      · rfl
  have hm₀n : 0 ≤ m₀ := fiberMass_nonneg P Z hP false
  -- the split
  have hsplit := score_le_split hP hP1 Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) Z
  have hent : ent P Z ≤ Real.log 2 := by
    have h1 := ent_le_log_card hP hP1 Z
    have h2 : ((univ.image Z).card : ℝ) ≤ 2 := by
      have := card_le_univ (univ.image Z)
      simp only [Fintype.card_bool] at this
      exact_mod_cast this
    have hpos : (0 : ℝ) < (univ.image Z).card := by
      have : (univ.image Z).Nonempty := by
        obtain ⟨x⟩ : Nonempty (Fin n × Fin m) := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          have : ∑ x : Fin n × Fin m, P x = 0 := by simp
          linarith
        exact ⟨Z x, mem_image_of_mem Z (mem_univ x)⟩
      exact_mod_cast this.card_pos
    exact h1.trans (Real.log_le_log hpos h2)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  -- rewrite the fiber sum as a sum over `Bool`
  have hbool : ∑ zz ∈ univ.image Z, fiberMass P Z zz * score (condLaw P Z zz) Prod.fst
      Prod.snd (fun x : Fin n × Fin m => c x.2) =
      m₁ * score (condLaw P Z true) Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) +
      m₀ * score (condLaw P Z false) Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) := by
    have hsub : univ.image Z ⊆ univ := subset_univ _
    rw [sum_subset hsub]
    · simp [hm₀, hm₁, add_comm]
    · intro x _ hx
      have : fiberMass P Z x = 0 := by
        unfold fiberMass
        apply sum_eq_zero
        intro ω _
        split_ifs with h'
        · exact absurd (mem_image_of_mem Z (mem_univ ω)) (h' ▸ hx)
        · rfl
      rw [this, zero_mul]
  -- the complementary part obeys the universal bound
  have hfalse : m₀ * score (condLaw P Z false) Prod.fst Prod.snd
      (fun x : Fin n × Fin m => c x.2) ≤ m₀ * ((h + β + κ) * Real.log (1 / ε)) + 1 := by
    rcases hm₀n.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hT0 := partTable_zero hε hε1 hT Z false h0
    have hb := zero_univ hε hT0 hU
    rw [div_le_iff₀ hl] at hb
    have hsc : tabScore (partTable p Z false) c =
        score (condLaw P Z false) Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) := rfl
    rw [hsc] at hb
    have hlogm : Real.log (1 / m₀) / Real.log (1 / ε) * Real.log (1 / ε) =
        Real.log (1 / m₀) := by field_simp
    have hb' : score (condLaw P Z false) Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) ≤
        (h + β + κ) * Real.log (1 / ε) + Real.log (1 / m₀) := by
      nlinarith [hb, hlogm]
    have := mul_log_inv_le_one h0
    nlinarith [mul_le_mul_of_nonneg_left hb' h0.le]
  have htrue : tabScore (partTable p Z true) c =
      score (condLaw P Z true) Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) := rfl
  have hscore : tabScore p c = score P Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) :=
    rfl
  rw [hbool] at hsplit
  rw [htrue]
  rw [hscore] at hS
  -- combine
  have hm0X : m₀ * ((h + β + κ) * Real.log (1 / ε)) =
      (h + β + κ) * Real.log (1 / ε) - m₁ * ((h + β + κ) * Real.log (1 / ε)) := by
    rw [show m₀ = 1 - m₁ by linarith]; ring
  have key : m₁ * ((h + β + κ) * Real.log (1 / ε)) - ((D + κ) * Real.log (1 / ε) + 4) ≤
      m₁ * score (condLaw P Z true) Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) := by
    linarith [hsplit, hfalse, hent, hS, hm0X]
  have hfinal : (h + β + κ) * Real.log (1 / ε) -
      score (condLaw P Z true) Prod.fst Prod.snd (fun x : Fin n × Fin m => c x.2) ≤
      ((D + κ) * Real.log (1 / ε) + 4) / m₁ := by
    rw [le_div_iff₀ hm]
    linarith [key]
  linarith [hfinal]

end Submission.Obl.br3_isotropic_uniform_rate_gap
