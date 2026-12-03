/- Adapted from: here:o060
Reusable finite assigned-row calculation from session x0568,
commits497a4b6/d286eae. Earlier LOT source attributions follow.
Only accepted library imports are used; no packet-model obligation is imported. -/
import Submission.Lib.BR3PacketScore.FrozenScore
import Submission.Lib.BR3PacketFinite.Retained

/- Generalized from this LOT tree, o150 session x0544,
branch x0544 at 4282d90, FiniteCut/RootClassTest.lean and
FiniteCut/KeyTableScore.lean. Their provenance is preserved:
Adapted from LOT o133 session x0474, branch x0474,
270e36b1bcdeda3392531c0a2273622a918162ae, RootClassTest.lean and
KeyTableScore.lean; in turn from LOT o084 session x0311,
a2d0eb6615d19eed2d988d06fd83f5d325a07bc9,
Submission/Obl/br3_gevrey_unit_population_moment/Prelim/RootCompare.lean.
Only the finite uniform-assignment calculations are used here. The assigned
key type is arbitrary, so no geometric family is chosen by this module. -/

namespace Submission.Lib.BR3AssignedRows

open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

section Uniform

variable {Key : Type*} {n k : ℕ} (cls : Finset (Fin n)) (E : Fin n → Key) (κ : Fin k → Key)

/-- The uniform table on a class with its assigned keys. -/
noncomputable def keyTable (T : Fin n) (j : Fin k) : ℝ :=
  if T ∈ cls ∧ E T = κ j then 1 / (cls.card : ℝ) else 0

variable {cls E κ}

theorem sum_key_eq (hinj : Function.Injective κ) {T : Fin n} {j₀ : Fin k} (hj₀ : κ j₀ = E T)
    (f : Fin k → ℝ) : ∑ j, (if E T = κ j then f j else 0) = f j₀ := by
  rw [Finset.sum_eq_single j₀]
  · simp [hj₀]
  · intro j _ hj
    have : ¬ E T = κ j := by
      intro h
      exact hj (hinj (h.symm.trans hj₀.symm))
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

theorem keyTable_row_mem (hinj : Function.Injective κ) {T : Fin n} (hT : T ∈ cls)
    {j₀ : Fin k} (hj₀ : κ j₀ = E T) (f : Fin k → ℝ) :
    ∑ j, keyTable cls E κ T j * f j = 1 / (cls.card : ℝ) * f j₀ := by
  have := sum_key_eq hinj hj₀ (fun j => 1 / (cls.card : ℝ) * f j)
  rw [← this]
  apply Finset.sum_congr rfl
  intro j _
  unfold keyTable
  by_cases h : E T = κ j
  · simp [hT, h]
  · simp [h]

theorem keyTable_row_not_mem {T : Fin n} (hT : T ∉ cls) (f : Fin k → ℝ) :
    ∑ j, keyTable cls E κ T j * f j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  simp [keyTable, hT]

theorem keyTable_row (hinj : Function.Injective κ) (hcov : ∀ T ∈ cls, ∃ j, κ j = E T)
    (T : Fin n) (f : Key → ℝ) :
    ∑ j, keyTable cls E κ T j * f (κ j) = if T ∈ cls then 1 / (cls.card : ℝ) * f (E T) else 0 := by
  by_cases hT : T ∈ cls
  · rw [if_pos hT]
    obtain ⟨j₀, hj₀⟩ := hcov T hT
    rw [keyTable_row_mem hinj hT hj₀ (fun j => f (κ j)), hj₀]
  · rw [if_neg hT]
    exact keyTable_row_not_mem hT _

end Uniform

theorem negMulLog_inv_natCast {N : ℕ} (hN : 0 < N) :
    Real.negMulLog (1 / (N : ℝ)) = 1 / (N : ℝ) * Real.log N := by
  unfold Real.negMulLog
  rw [one_div, Real.log_inv]
  ring

section KeyTable

variable {Key : Type*} {n k : ℕ} (cls : Finset (Fin n)) (E : Fin n → Key)
  (κ : Fin k → Key)

theorem keyTable_nonneg (i : Fin n) (j : Fin k) : 0 ≤ keyTable cls E κ i j := by
  unfold keyTable
  split_ifs <;> positivity

theorem keyTable_column (j : Fin k) :
    (∑ i, keyTable cls E κ i j) = ((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card := by
  classical
  unfold keyTable
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hf : Finset.univ.filter (fun i => i ∈ cls ∧ E i = κ j) =
      cls.filter (fun i => E i = κ j) := by ext i; simp
  rw [hf]
  ring

variable {cls E κ}

theorem keyTable_probability (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty) :
    (∑ i, ∑ j, keyTable cls E κ i j) = 1 := by
  classical
  have hrow (i : Fin n) : (∑ j, keyTable cls E κ i j) =
      if i ∈ cls then 1 / (cls.card : ℝ) else 0 := by
    simpa only [mul_one] using keyTable_row hinj hcov i (fun _ => (1 : ℝ))
  simp_rw [hrow]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hN : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  exact mul_one_div_cancel hN.ne'

theorem sum_key_fiber_card (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty) :
    (∑ j, ((cls.filter (fun i => E i = κ j)).card : ℝ)) = cls.card := by
  have h := keyTable_probability hinj hcov hne
  rw [Finset.sum_comm] at h
  simp_rw [keyTable_column, ← Finset.sum_div] at h
  have hN : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  exact (div_eq_one_iff_eq hN.ne').mp h

/-- Exact score of the actual uniform table assigned to its geometric
keys. This remains valid after an arbitrary restriction of the rows. -/
theorem keyTable_packetScore (hinj : Function.Injective κ)
    (hcov : ∀ i ∈ cls, ∃ j, κ j = E i) (hne : cls.Nonempty)
    (co : Fin n → ℂ) (ℓ : ℝ) (wt : Fin k → ℝ) :
    packetScoreNat (keyTable cls E κ) (fun i => ‖co i‖ ^ 2) wt ℓ =
      Real.log cls.card + (3 / 2 : ℝ) *
        (∑ i ∈ cls, (1 / (cls.card : ℝ)) * Real.log (‖co i‖ ^ 2)) +
      (1 / 2 : ℝ) * ∑ j,
        (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
          (Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ) +
            ℓ * wt j) := by
  classical
  have hN : 0 < (cls.card : ℝ) := by exact_mod_cast hne.card_pos
  have hrow (i : Fin n) : (∑ j, keyTable cls E κ i j) =
      if i ∈ cls then 1 / (cls.card : ℝ) else 0 := by
    simpa only [mul_one] using keyTable_row hinj hcov i (fun _ => (1 : ℝ))
  have hent : (∑ i, Real.negMulLog (∑ j, keyTable cls E κ i j)) = Real.log cls.card := by
    simp_rw [hrow]
    have he (i : Fin n) : Real.negMulLog (if i ∈ cls then 1 / (cls.card : ℝ) else 0) =
        if i ∈ cls then (1 / (cls.card : ℝ)) * Real.log cls.card else 0 := by
      split_ifs
      · exact negMulLog_inv_natCast hne.card_pos
      · simp
    simp_rw [he]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hm : (∑ i, ∑ j, keyTable cls E κ i j * Real.log (‖co i‖ ^ 2)) =
      ∑ i ∈ cls, (1 / (cls.card : ℝ)) * Real.log (‖co i‖ ^ 2) := by
    simp_rw [← Finset.sum_mul, hrow, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hc : (∑ i, ∑ j, keyTable cls E κ i j *
      Real.log ((∑ l, keyTable cls E κ l j) / keyTable cls E κ i j)) =
      ∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
        Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← keyTable_column cls E κ j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ cls ∧ E i = κ j
    · rw [keyTable_column, show keyTable cls E κ i j = 1 / (cls.card : ℝ) by
        simp only [keyTable, if_pos h]]
      congr 2
      field_simp
    · simp only [keyTable, if_neg h, zero_mul]
  have hw : (∑ i, ∑ j, keyTable cls E κ i j * wt j) =
      ∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
        wt j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, keyTable_column]
  rw [packetScoreNat_eq_frozen _ (keyTable_nonneg cls E κ) _ _ _]
  rw [hent, hm, hc, hw]
  have hid : (∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
      (Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ) + ℓ * wt j)) =
      (∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
        Real.log ((cls.filter (fun i => E i = κ j)).card : ℝ)) +
      ℓ * ∑ j, (((cls.filter (fun i => E i = κ j)).card : ℝ) / cls.card) *
        wt j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hid]
  ring

end KeyTable


/- The retained-query calculation also adapts LOT o150 x0544 at4282d90,
FiniteCut/RetainedClassTest.lean; originally LOT o133 x0474,
270e36b1bcdeda3392531c0a2273622a918162ae, RetainedClassTest.lean,
with the x0311 RootCompare provenance above. The scalar retention theorem
it invokes is IMPORTED from accepted BR3PacketFinite.Retained. -/

/-- A uniform retained assigned query, with no rechoice of its keys.
The fixed scalar assigned-fiber profile gives the full logarithmic
retention cost even when different fibers retain unequal fractions. -/
theorem retained_assigned_packet_query {Key : Type*} {n k : ℕ}
    {co : Fin n → ℂ} {ℓ ξ g mk : ℝ}
    (hℓ : 0 < ℓ) (pop whole ret : Finset (Fin n))
    (hwhole : whole ⊆ pop) (hret : ret ⊆ whole) (hne : ret.Nonempty)
    (E : Fin n → Key) (κ : Fin k → Key) (hinj : Function.Injective κ)
    (hcov : ∀ T ∈ whole, ∃ j, κ j = E T)
    (wt : Fin k → ℝ) (weight : Key → ℝ) (hweight : ∀ j, wt j = weight (κ j))
    (hfib : ∀ T ∈ whole, pop.filter (fun y => E y = E T) ⊆ whole ∧
      g - ξ - weight (E T) < Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) / ℓ)
    (hmk : 0 < mk) (hco : ∀ T ∈ ret, mk * Real.exp (-(ξ * ℓ)) < ‖co T‖ ^ 2) :
    let q := keyTable ret E κ
    (∀ T j, 0 ≤ q T j) ∧ (∑ T, ∑ j, q T j) = 1 ∧
      (∀ T j, 0 < q T j → T ∈ ret ∧ E T = κ j) ∧
      (∀ T j, 0 < q T j → co T ≠ 0) ∧
      (∀ T, (∑ j, q T j) = if T ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      Real.log (whole.card : ℝ) + (3 / 2) * Real.log mk + (1 / 2) * g * ℓ -
        (3 / 2) * Real.log ((whole.card : ℝ) / ret.card) ≤
          packetScoreNat q (fun i => ‖co i‖ ^ 2) wt ℓ + 2 * ξ * ℓ := by
  classical
  have hcovret : ∀ T ∈ ret, ∃ j, κ j = E T := fun T hT => hcov T (hret hT)
  have hwhole_ne : whole.Nonempty := hne.mono hret
  let q := keyTable ret E κ
  let nf : Fin k → ℝ := fun j => ((whole.filter (fun i => E i = κ j)).card : ℝ)
  let rf : Fin k → ℝ := fun j => ((ret.filter (fun i => E i = κ j)).card : ℝ)
  have hn : ∀ j ∈ Finset.univ, 0 ≤ nf j := fun j _ => Nat.cast_nonneg _
  have hr : ∀ j ∈ Finset.univ, 0 ≤ rf j := fun j _ => Nat.cast_nonneg _
  have hsub : ∀ j ∈ Finset.univ, rf j ≤ nf j := by
    intro j _
    dsimp only [rf, nf]
    exact_mod_cast Finset.card_le_card (show ret.filter (fun i => E i = κ j) ⊆
      whole.filter (fun i => E i = κ j) from fun _ h =>
        Finset.mem_filter.mpr ⟨hret (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩)
  have hNF : (∑ j, nf j) = whole.card := sum_key_fiber_card hinj hcov hwhole_ne
  have hRF : (∑ j, rf j) = ret.card := sum_key_fiber_card hinj hcovret hne
  have hNr : 0 < (ret.card : ℝ) := by exact_mod_cast hne.card_pos
  have hfibeq (T : Fin n) (hT : T ∈ whole) :
      whole.filter (fun y => E y = E T) = pop.filter (fun y => E y = E T) := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_filter.mpr ⟨hwhole (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
    · intro hy
      exact Finset.mem_filter.mpr ⟨(hfib T hT).1 hy, (Finset.mem_filter.mp hy).2⟩
  have hcap : ∀ j ∈ Finset.univ, 0 < rf j →
      g * ℓ - ξ * ℓ ≤ Real.log (nf j) + ℓ * weight (κ j) := by
    intro j _ hj
    dsimp only [rf] at hj
    have hpos : 0 < (ret.filter (fun i => E i = κ j)).card := by exact_mod_cast hj
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
    obtain ⟨hTr, hEκ⟩ := Finset.mem_filter.mp hT
    have hf := (hfib T (hret hTr)).2
    rw [lt_div_iff₀ hℓ] at hf
    change g * ℓ - ξ * ℓ ≤
      Real.log ((whole.filter (fun y => E y = κ j)).card : ℝ) + ℓ * weight (κ j)
    rw [← hEκ, hfibeq T (hret hTr)]
    nlinarith only [hf]
  have hscalar := Submission.Lib.BR3PacketFinite.retained_packet_score_ge Finset.univ nf rf
    (fun j => ℓ * weight (κ j)) hn hr hsub (by rw [hRF]; exact hNr)
    (m := mk) hcap
  rw [hNF, hRF] at hscalar
  have hscore := keyTable_packetScore hinj hcovret hne co ℓ wt
  change packetScoreNat q (fun i => ‖co i‖ ^ 2) wt ℓ = Real.log ret.card +
    (3 / 2 : ℝ) * (∑ T ∈ ret, (1 / (ret.card : ℝ)) * Real.log (‖co T‖ ^ 2)) +
    (1 / 2 : ℝ) * ∑ j, (rf j / ret.card) * (Real.log (rf j) +
      ℓ * wt j) at hscore
  simp_rw [hweight] at hscore
  have hmass : Real.log mk - ξ * ℓ ≤
      ∑ T ∈ ret, (1 / (ret.card : ℝ)) * Real.log (‖co T‖ ^ 2) := by
    have hlog (T : Fin n) (hT : T ∈ ret) : Real.log mk - ξ * ℓ < Real.log (‖co T‖ ^ 2) := by
      have h := Real.log_lt_log (mul_pos hmk (Real.exp_pos _)) (hco T hT)
      rw [Real.log_mul hmk.ne' (Real.exp_pos _).ne', Real.log_exp] at h
      linarith
    have hsum := Finset.sum_le_sum (fun T hT =>
      mul_le_mul_of_nonneg_left (hlog T hT).le (show 0 ≤ 1 / (ret.card : ℝ) by positivity))
    have hc : (∑ T ∈ ret, (1 / (ret.card : ℝ)) * (Real.log mk - ξ * ℓ)) =
        Real.log mk - ξ * ℓ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
    rwa [hc] at hsum
  refine ⟨keyTable_nonneg ret E κ, keyTable_probability hinj hcovret hne,
    ?_, ?_, ?_, ?_⟩
  · intro T j h
    unfold keyTable at h
    split_ifs at h with hmem
    · exact hmem
    · exact (lt_irrefl _ h).elim
  · intro T j h
    have hT : T ∈ ret ∧ E T = κ j := by
      unfold keyTable at h
      split_ifs at h with hmem
      · exact hmem
      · exact (lt_irrefl _ h).elim
    intro hz
    have hc := hco T hT.1
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
    exact (not_lt_of_ge (mul_pos hmk (Real.exp_pos _)).le) hc
  · intro T
    simpa only [mul_one] using keyTable_row hinj hcovret T (fun _ => (1 : ℝ))
  · nlinarith only [hscalar, hscore, hmass]



end Submission.Lib.BR3AssignedRows
