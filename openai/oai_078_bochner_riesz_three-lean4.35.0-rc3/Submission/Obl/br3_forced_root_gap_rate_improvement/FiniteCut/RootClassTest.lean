-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/RootClassTest.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/RootClassTest.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

/-
Adapted from this LOT tree, o084, session x0311, branch x0311 at a2d0eb6615d19eed2d988d06fd83f5d325a07bc9.
Source: Submission/Obl/br3_gevrey_unit_population_moment/Prelim/RootCompare.lean
The proof of class_root_compare is made constructive: the supplied upper
root-bound premise is removed, and the literal uniform test and score are
returned. The table calculations are from that workspace proof.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CapClasses

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open Finset Submission.Lib.BR3PacketScore
open scoped Classical

section Uniform

variable {n k : ℕ} (cls : Finset (Fin n)) (E : Fin n → CapKey n) (κ : Fin k → CapKey n)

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
    (T : Fin n) (f : CapKey n → ℝ) :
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

/-- A greedy whole class produces an actual uniform coefficient-root test.
The statement returns the test and its precise row marginal, rather than
only an inequality against a supplied upper root certificate. -/
theorem exists_class_root_test {n : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
    {ε ℓ γ H ξ g mk : ℝ}
    (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hξ : 0 < ξ)
    (pop cls : Finset (Fin n)) (hcls : cls ⊆ pop) (hne : cls.Nonempty)
    (E : Fin n → CapKey n)
    (hE : ∀ T ∈ cls, E T ∈ meshMenu V X pop ε ξ H ∧ T ∈ (E T).1)
    (hfib : ∀ T ∈ cls, pop.filter (fun y => E y = E T) ⊆ cls ∧
      g - ξ - keyWeight γ ξ (E T) <
        Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) / ℓ)
    (hmk : 0 < mk) (hco : ∀ T ∈ cls, mk * Real.exp (-(ξ * ℓ)) < ‖co T‖ ^ 2) :
    ∃ (k : ℕ) (q : Fin n → Fin k → ℝ)
      (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2) (b a : Fin k → ℝ),
      (∀ T j, 0 ≤ q T j) ∧ (∑ T, ∑ j, q T j) = 1 ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H) ∧
      (∀ T j, 0 < q T j → co T ≠ 0 ∧
        InRect (U j) (z j) (ε ^ b j) (ε ^ a j) (V T) ∧
        InRect (U j) (w j) (ε ^ b j) (ε ^ a j) (X T)) ∧
      (∀ T, (∑ j, q T j) = if T ∈ cls then 1 / (cls.card : ℝ) else 0) ∧
      Real.log (cls.card : ℝ) + (3 / 2) * Real.log mk + (1 / 2) * g * ℓ ≤
        rootScoreNat q co γ ℓ b a + 2 * ξ * ℓ := by
  set img := cls.image E with himg
  set κ : Fin img.card → CapKey n := fun j => (img.equivFin.symm j).1 with hκ
  have hinj : Function.Injective κ := by
    intro i j h
    have := Subtype.ext h
    exact img.equivFin.symm.injective this
  have hcov : ∀ T ∈ cls, ∃ j, κ j = E T := by
    intro T hT
    refine ⟨img.equivFin ⟨E T, Finset.mem_image_of_mem E hT⟩, ?_⟩
    simp [hκ]
  have hκmenu : ∀ j, κ j ∈ meshMenu V X pop ε ξ H := by
    intro j
    have hmem : κ j ∈ img := (img.equivFin.symm j).2
    obtain ⟨T, hT, hTE⟩ := Finset.mem_image.mp hmem
    rw [← hTE]
    exact (hE T hT).1
  have hκspec : ∀ j, (κ j).2.1 ≤ (κ j).2.2 ∧ (κ j).2.2 ≤ ⌊H / ξ⌋₊ ∧
      ∃ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2), (κ j).1 =
        capAtoms V X pop U z w (ε ^ (((κ j).2.1 : ℝ) * ξ)) (ε ^ (((κ j).2.2 : ℝ) * ξ)) := by
    intro j
    have h := hκmenu j
    simp only [meshMenu, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    exact ⟨h.2.1, by omega, h.2.2⟩
  choose hle hleH U z w hUzw using hκspec
  set N := cls.card with hN
  have hNpos : 0 < N := hne.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set q := keyTable cls E κ with hq
  set b : Fin img.card → ℝ := fun j => ((κ j).2.1 : ℝ) * ξ with hb
  set a : Fin img.card → ℝ := fun j => ((κ j).2.2 : ℝ) * ξ with ha
  -- the table is admissible
  have hq0 : ∀ T j, 0 ≤ q T j := by
    intro T j
    simp only [hq, keyTable]
    split_ifs
    · positivity
    · exact le_rfl
  have hrow : ∀ T (f : CapKey n → ℝ), ∑ j, q T j * f (κ j) =
      if T ∈ cls then 1 / (N : ℝ) * f (E T) else 0 :=
    fun T f => keyTable_row hinj hcov T f
  have hsum1 : ∑ T, ∑ j, q T j = 1 := by
    have : ∀ T, ∑ j, q T j = if T ∈ cls then 1 / (N : ℝ) else 0 := by
      intro T
      have := hrow T (fun _ => 1)
      simp only [mul_one] at this
      exact this
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← hN]
    field_simp
  have hpos_mem : ∀ T j, 0 < q T j → T ∈ cls ∧ E T = κ j := by
    intro T j h
    simp only [hq, keyTable] at h
    split_ifs at h with h'
    · exact h'
    · exact absurd h (lt_irrefl 0)
  have hwidth : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H := by
    intro j
    refine ⟨by positivity, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle j) hξ.le
    · have h1 : (((κ j).2.2 : ℕ) : ℝ) ≤ (⌊H / ξ⌋₊ : ℝ) := by exact_mod_cast hleH j
      have h2 : (⌊H / ξ⌋₊ : ℝ) ≤ H / ξ := Nat.floor_le (div_nonneg hH hξ.le)
      calc a j = ((κ j).2.2 : ℝ) * ξ := rfl
        _ ≤ H / ξ * ξ := mul_le_mul_of_nonneg_right (h1.trans h2) hξ.le
        _ = H := by field_simp
  have hcompat : ∀ T j, 0 < q T j → co T ≠ 0 ∧
      InRect (U j) (z j) (ε ^ b j) (ε ^ a j) (V T) ∧
      InRect (U j) (w j) (ε ^ b j) (ε ^ a j) (X T) := by
    intro T j h
    obtain ⟨hT, hTE⟩ := hpos_mem T j h
    refine ⟨?_, ?_⟩
    · intro h0
      have := hco T hT
      rw [h0, norm_zero] at this
      have : 0 < mk * Real.exp (-(ξ * ℓ)) := by positivity
      linarith
    · have hmemE := (hE T hT).2
      rw [hTE, hUzw j] at hmemE
      simp only [capAtoms, Finset.mem_filter] at hmemE
      exact hmemE.2
  -- compute the four terms of the score
  have hfibcls : ∀ T ∈ cls, cls.filter (fun y => E y = E T) = pop.filter (fun y => E y = E T) := by
    intro T hT
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hyE⟩; exact ⟨hcls hy, hyE⟩
    · rintro ⟨hy, hyE⟩
      exact ⟨(hfib T hT).1 (Finset.mem_filter.mpr ⟨hy, hyE⟩), hyE⟩
  have hcol : ∀ j, ∑ T, q T j = ((cls.filter (fun y => E y = κ j)).card : ℝ) / N := by
    intro j
    simp only [hq, keyTable]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter (fun T => T ∈ cls ∧ E T = κ j)) = cls.filter (fun y => E y = κ j) := by
      ext y; simp
    rw [this]
    ring
  have hchoose : ∀ T (hT : T ∈ cls), κ (Classical.choose (hcov T hT)) = E T :=
    fun T hT => Classical.choose_spec (hcov T hT)
  -- term 1
  have t1 : (∑ T, Real.negMulLog (∑ j, q T j)) = Real.log N := by
    have : ∀ T, ∑ j, q T j = if T ∈ cls then 1 / (N : ℝ) else 0 := by
      intro T
      have := hrow T (fun _ => 1)
      simp only [mul_one] at this
      exact this
    simp_rw [this]
    have h2 : ∀ T, Real.negMulLog (if T ∈ cls then 1 / (N : ℝ) else 0) =
        if T ∈ cls then 1 / (N : ℝ) * Real.log N else 0 := by
      intro T
      split_ifs
      · exact negMulLog_inv_natCast hNpos
      · simp
    simp_rw [h2]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← hN]
    field_simp
  -- term 2
  have t2 : (∑ T, ∑ j, q T j * Real.log ((∑ l, q l j) / q T j)) =
      ∑ T ∈ cls, 1 / (N : ℝ) *
        Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) := by
    have : ∀ T, ∑ j, q T j * Real.log ((∑ l, q l j) / q T j) =
        if T ∈ cls then 1 / (N : ℝ) *
          Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) else 0 := by
      intro T
      by_cases hT : T ∈ cls
      · rw [if_pos hT]
        have hj₀ := hchoose T hT
        set j₀ := Classical.choose (hcov T hT)
        rw [Finset.sum_eq_single j₀]
        · have hqT : q T j₀ = 1 / (N : ℝ) := by
            simp [hq, keyTable, hT, hj₀, hN]
          rw [hqT, hcol j₀, hj₀, hfibcls T hT]
          congr 1
          field_simp
        · intro j _ hj
          have : q T j = 0 := by
            simp only [hq, keyTable]
            rw [if_neg]
            rintro ⟨_, h⟩
            exact hj (hinj (h.symm.trans hj₀.symm))
          rw [this, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · rw [if_neg hT]
        apply Finset.sum_eq_zero
        intro j _
        simp [hq, keyTable, hT]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  -- term 3
  have t3 : (∑ T, ∑ j, q T j * Real.log (‖co T‖ ^ 2)) =
      ∑ T ∈ cls, 1 / (N : ℝ) * Real.log (‖co T‖ ^ 2) := by
    have : ∀ T, ∑ j, q T j * Real.log (‖co T‖ ^ 2) =
        if T ∈ cls then 1 / (N : ℝ) * Real.log (‖co T‖ ^ 2) else 0 := by
      intro T
      exact hrow T (fun _ => Real.log (‖co T‖ ^ 2))
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  -- term 4
  have t4 : (∑ T, ∑ j, q T j * apWeight γ (b j) (a j)) =
      ∑ T ∈ cls, 1 / (N : ℝ) * keyWeight γ ξ (E T) := by
    have : ∀ T, ∑ j, q T j * apWeight γ (b j) (a j) =
        if T ∈ cls then 1 / (N : ℝ) * keyWeight γ ξ (E T) else 0 := by
      intro T
      exact hrow T (fun κ' => keyWeight γ ξ κ')
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  -- lower bounds termwise
  have hlogfib : ∀ T ∈ cls, (g - ξ - keyWeight γ ξ (E T)) * ℓ <
      Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) := by
    intro T hT
    have := (hfib T hT).2
    rwa [lt_div_iff₀ hℓ] at this
  have hlogco : ∀ T ∈ cls, Real.log mk - ξ * ℓ < Real.log (‖co T‖ ^ 2) := by
    intro T hT
    have h := hco T hT
    have hpos : 0 < mk * Real.exp (-(ξ * ℓ)) := by positivity
    have := Real.log_lt_log hpos h
    rw [Real.log_mul hmk.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have hsum2 : ∑ T ∈ cls, 1 / (N : ℝ) * ((g - ξ - keyWeight γ ξ (E T)) * ℓ) ≤
      ∑ T ∈ cls, 1 / (N : ℝ) * Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) :=
    Finset.sum_le_sum fun T hT =>
      mul_le_mul_of_nonneg_left (hlogfib T hT).le (by positivity)
  have hsum3 : ∑ T ∈ cls, 1 / (N : ℝ) * (Real.log mk - ξ * ℓ) ≤
      ∑ T ∈ cls, 1 / (N : ℝ) * Real.log (‖co T‖ ^ 2) :=
    Finset.sum_le_sum fun T hT =>
      mul_le_mul_of_nonneg_left (hlogco T hT).le (by positivity)
  have hconst : ∑ T ∈ cls, 1 / (N : ℝ) * (Real.log mk - ξ * ℓ) = Real.log mk - ξ * ℓ := by
    rw [Finset.sum_const, nsmul_eq_mul, ← hN]
    field_simp
  have hsplit : ∑ T ∈ cls, 1 / (N : ℝ) * ((g - ξ - keyWeight γ ξ (E T)) * ℓ) =
      (g - ξ) * ℓ - ℓ * ∑ T ∈ cls, 1 / (N : ℝ) * keyWeight γ ξ (E T) := by
    have : ∀ T ∈ cls, 1 / (N : ℝ) * ((g - ξ - keyWeight γ ξ (E T)) * ℓ) =
        1 / (N : ℝ) * ((g - ξ) * ℓ) - ℓ * (1 / (N : ℝ) * keyWeight γ ξ (E T)) := by
      intro T _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    have e1 : ∑ T ∈ cls, 1 / (N : ℝ) * ((g - ξ) * ℓ) = (g - ξ) * ℓ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hN]
      field_simp
    have e2 : ∑ T ∈ cls, ℓ * (1 / (N : ℝ) * keyWeight γ ξ (E T)) =
        ℓ * ∑ T ∈ cls, 1 / (N : ℝ) * keyWeight γ ξ (E T) := by
      rw [Finset.mul_sum]
    rw [e1, e2]
  refine ⟨img.card, q, U, z, w, b, a, hq0, hsum1, hwidth, hcompat, ?_, ?_⟩
  · intro T
    have h := hrow T (fun _ => 1)
    simpa only [mul_one] using h
  · unfold rootScoreNat
    rw [t1, t2, t3, t4]
    nlinarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
