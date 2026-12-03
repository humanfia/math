-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/RetainedClassTest.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/RetainedClassTest.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.KeyTableScore

/-! The geometric key realization is extracted from RootClassTest, whose
construction adapts this LOT tree, o084, x0311 at
a2d0eb6615d19eed2d988d06fd83f5d325a07bc9,
Submission/Obl/br3_gevrey_unit_population_moment/Prelim/RootCompare.lean.
The retained probability table and its lower bound below use the ACCEPTED
BR3PacketFinite.Retained inequality for arbitrary per-fiber retentions. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

/-- Realize all assigned keys by actual oriented geometric caps. -/
theorem exists_geometric_key_family {n : ℕ} {V X : Fin n → E2} {ε ξ H : ℝ}
    (hH : 0 ≤ H) (hξ : 0 < ξ) (pop cls : Finset (Fin n))
    (E : Fin n → CapKey n)
    (hE : ∀ T ∈ cls, E T ∈ meshMenu V X pop ε ξ H ∧ T ∈ (E T).1) :
    ∃ (k : ℕ) (κ : Fin k → CapKey n)
      (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2) (b a : Fin k → ℝ),
      Function.Injective κ ∧ (∀ T ∈ cls, ∃ j, κ j = E T) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H) ∧
      (∀ T ∈ cls, ∀ j, E T = κ j →
        InRect (U j) (z j) (ε ^ b j) (ε ^ a j) (V T) ∧
        InRect (U j) (w j) (ε ^ b j) (ε ^ a j) (X T)) ∧
      (∀ γ j, apWeight γ (b j) (a j) = keyWeight γ ξ (κ j)) := by
  classical
  let img := cls.image E
  let κ : Fin img.card → CapKey n := fun j => (img.equivFin.symm j).1
  have hinj : Function.Injective κ := by
    intro i j h
    exact img.equivFin.symm.injective (Subtype.ext h)
  have hcov : ∀ T ∈ cls, ∃ j, κ j = E T := by
    intro T hT
    refine ⟨img.equivFin ⟨E T, Finset.mem_image_of_mem E hT⟩, ?_⟩
    simp only [κ, Equiv.symm_apply_apply]
  have hmenu : ∀ j, κ j ∈ meshMenu V X pop ε ξ H := by
    intro j
    have hmem : κ j ∈ img := (img.equivFin.symm j).2
    obtain ⟨T, hT, hTE⟩ := Finset.mem_image.mp hmem
    rw [← hTE]
    exact (hE T hT).1
  have hspec : ∀ j, (κ j).2.1 ≤ (κ j).2.2 ∧ (κ j).2.2 ≤ ⌊H / ξ⌋₊ ∧
      ∃ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2), (κ j).1 =
        capAtoms V X pop U z w (ε ^ (((κ j).2.1 : ℝ) * ξ))
          (ε ^ (((κ j).2.2 : ℝ) * ξ)) := by
    intro j
    have h := hmenu j
    simp only [meshMenu, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    exact ⟨h.2.1, by omega, h.2.2⟩
  choose hle hleH U z w hcap using hspec
  let b : Fin img.card → ℝ := fun j => ((κ j).2.1 : ℝ) * ξ
  let a : Fin img.card → ℝ := fun j => ((κ j).2.2 : ℝ) * ξ
  refine ⟨img.card, κ, U, z, w, b, a, hinj, hcov, ?_, ?_, fun _ _ => rfl⟩
  · intro j
    refine ⟨by positivity, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle j) hξ.le
    · have h1 : (((κ j).2.2 : ℕ) : ℝ) ≤ (⌊H / ξ⌋₊ : ℝ) := by exact_mod_cast hleH j
      have h2 : (⌊H / ξ⌋₊ : ℝ) ≤ H / ξ := Nat.floor_le (div_nonneg hH hξ.le)
      calc
        a j ≤ H / ξ * ξ := mul_le_mul_of_nonneg_right (h1.trans h2) hξ.le
        _ = H := div_mul_cancel₀ _ hξ.ne'
  · intro T hT j hj
    have hm := (hE T hT).2
    rw [hj, hcap j] at hm
    exact (Finset.mem_filter.mp hm).2

/-- An arbitrary nonempty retained subset has an actual uniform root
query, even when the assigned cap fibers retain different fractions. -/
theorem exists_retained_class_root_test {n : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
    {ε ℓ γ H ξ g mk : ℝ} (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hξ : 0 < ξ)
    (pop whole ret : Finset (Fin n)) (hwhole : whole ⊆ pop) (hret : ret ⊆ whole)
    (hne : ret.Nonempty) (E : Fin n → CapKey n)
    (hE : ∀ T ∈ whole, E T ∈ meshMenu V X pop ε ξ H ∧ T ∈ (E T).1)
    (hfib : ∀ T ∈ whole, pop.filter (fun y => E y = E T) ⊆ whole ∧
      g - ξ - keyWeight γ ξ (E T) <
        Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) / ℓ)
    (hmk : 0 < mk) (hco : ∀ T ∈ ret, mk * Real.exp (-(ξ * ℓ)) < ‖co T‖ ^ 2) :
    ∃ (k : ℕ) (q : Fin n → Fin k → ℝ)
      (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2) (b a : Fin k → ℝ),
      (∀ T j, 0 ≤ q T j) ∧ (∑ T, ∑ j, q T j) = 1 ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H) ∧
      (∀ T j, 0 < q T j → co T ≠ 0 ∧
        InRect (U j) (z j) (ε ^ b j) (ε ^ a j) (V T) ∧
        InRect (U j) (w j) (ε ^ b j) (ε ^ a j) (X T)) ∧
      (∀ T, (∑ j, q T j) = if T ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      Real.log (whole.card : ℝ) + (3 / 2) * Real.log mk + (1 / 2) * g * ℓ -
        (3 / 2) * Real.log ((whole.card : ℝ) / ret.card) ≤
          rootScoreNat q co γ ℓ b a + 2 * ξ * ℓ := by
  classical
  obtain ⟨k, κ, U, z, w, b, a, hinj, hcov, hshape, hgeom, hweight⟩ :=
    exists_geometric_key_family hH hξ pop whole E hE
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
      g * ℓ - ξ * ℓ ≤ Real.log (nf j) + ℓ * keyWeight γ ξ (κ j) := by
    intro j _ hj
    dsimp only [rf] at hj
    have hpos : 0 < (ret.filter (fun i => E i = κ j)).card := by exact_mod_cast hj
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
    obtain ⟨hTr, hEκ⟩ := Finset.mem_filter.mp hT
    have hf := (hfib T (hret hTr)).2
    rw [lt_div_iff₀ hℓ] at hf
    change g * ℓ - ξ * ℓ ≤
      Real.log ((whole.filter (fun y => E y = κ j)).card : ℝ) + ℓ * keyWeight γ ξ (κ j)
    rw [← hEκ, hfibeq T (hret hTr)]
    nlinarith only [hf]
  have hscalar := Submission.Lib.BR3PacketFinite.retained_packet_score_ge Finset.univ nf rf
    (fun j => ℓ * keyWeight γ ξ (κ j)) hn hr hsub (by rw [hRF]; exact hNr)
    (m := mk) hcap
  rw [hNF, hRF] at hscalar
  have hscore := keyTable_rootScoreNat hinj hcovret hne co γ ℓ b a
  change rootScoreNat q co γ ℓ b a = Real.log ret.card +
    (3 / 2 : ℝ) * (∑ T ∈ ret, (1 / (ret.card : ℝ)) * Real.log (‖co T‖ ^ 2)) +
    (1 / 2 : ℝ) * ∑ j, (rf j / ret.card) * (Real.log (rf j) +
      ℓ * apWeight γ (b j) (a j)) at hscore
  simp_rw [hweight γ] at hscore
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
  refine ⟨k, q, U, z, w, b, a, keyTable_nonneg ret E κ,
    keyTable_probability hinj hcovret hne, hshape, ?_, ?_, ?_⟩
  · intro T j h
    have hT : T ∈ ret ∧ E T = κ j := by
      unfold q keyTable at h
      split_ifs at h with hmem
      · exact hmem
      · exact (lt_irrefl _ h).elim
    refine ⟨?_, hgeom T (hret hT.1) j hT.2⟩
    intro hz
    have hc := hco T hT.1
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
    exact (not_lt_of_ge (mul_pos hmk (Real.exp_pos _)).le) hc
  · intro T
    simpa only [mul_one] using keyTable_row hinj hcovret T (fun _ => (1 : ℝ))
  · nlinarith only [hscalar, hscore, hmass]

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
