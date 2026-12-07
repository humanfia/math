-- Adapted from this LOT tree, obligation o139, session x0595, commit ea897b30e003c36a7a6fa6e34734a161f5c6ef75
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SelectedMassFloor.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SourcePrecision
import Submission.Obl.br3_packet_preliminary_rate.BoxBessel

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace PacketSystem

/-- A singleton of the ACCEPTED box Bessel estimate bounds every actual
subclass pairing by its literal coefficient mass bin and source count. -/
theorem exists_subclass_mass_bin_bound (B : ClassBounds) (hB : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (F : Finset (Fin S.n)) (O : Fin S.m) (m : ℝ), 0 ≤ m →
      (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ m) →
      ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤ C * (S.n : ℝ) * m := by
  obtain ⟨C, hC, hBessel⟩ := Submission.Obl.br3_packet_preliminary_rate.boxBessel_of_valid B hB
  refine ⟨C, hC, ?_⟩
  intro S hS F O m hm hco
  have hh := hBessel S hS (S.box (S.c O)) {O} (by simp) F S.co
  simp only [Finset.sum_singleton] at hh
  have hsum : (∑ i ∈ F, ‖S.co i‖ ^ 2) ≤ (S.n : ℝ) * m := by
    calc
      _ ≤ ∑ _i ∈ F, m := Finset.sum_le_sum hco
      _ = (F.card : ℝ) * m := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show F.card ≤ S.n by
          simpa only [Fintype.card_fin] using Finset.card_le_univ F)) hm
  exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsum hC])

/-- An occupied winning mass bin has a polynomial floor relative to the
ORIGINAL root energy. No localized-input energy comparison is needed.
The actual box Bessel bound and colored source count are constructed. -/
theorem exists_selected_polynomial_mass_floor_precision (B : ClassBounds) (hB : B.Valid)
    (Cmass Q : ℝ) (degree : ℕ) (hmass : 0 ≤ Cmass) (hQ : 0 ≤ Q) (P : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (Eoriginal Moriginal m : ℝ) (q : ℕ) (F : Finset (Fin S.n)) (O : Fin S.m),
      0 ≤ m → (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ m) →
      S.ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cmass * (q : ℝ) ^ 2 * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 →
      (q : ℝ) ≤ Q * ((S.n : ℝ) + 1) ^ degree →
      S.ε ^ (P + (4 * (degree : ℝ) + 2) * B.Hhi + 1) * Eoriginal ≤ m := by
  obtain ⟨Cb, hCb, hbin⟩ := exists_subclass_mass_bin_bound B hB
  let K₀ := (B.J : ℝ) * (10 * B.R) ^ 4 + 1
  let C := Cmass * Cb * (Q * K₀ ^ degree) ^ 2 * K₀
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨1 / (C + 1), by positivity, ?_⟩
  intro S hS hsmall Eoriginal Moriginal m q F O hm hco hfloor hM hq
  have he := hS.1
  have he1 := hS.2.1.le
  have hH : 0 ≤ B.Hhi := by linarith [hB.2.1, hB.2.2.1, hB.2.2.2.1]
  have hone : 1 ≤ S.ε ^ (-2 * B.Hhi) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he1 (by linarith)
  have hn : (S.n : ℝ) ≤ K₀ * S.ε ^ (-2 * B.Hhi) := by
    have hh := card_source_polynomial hB hS
    dsimp only [K₀]
    nlinarith only [hh, Real.rpow_pos_of_pos he (-2 * B.Hhi)]
  have hn1 : (S.n : ℝ) + 1 ≤ K₀ * S.ε ^ (-2 * B.Hhi) := by
    have hh := card_source_polynomial hB hS
    dsimp only [K₀]
    nlinarith only [hh, hone]
  have hq' : (q : ℝ) ≤ (Q * K₀ ^ degree) * S.ε ^ (-2 * (degree : ℝ) * B.Hhi) := by
    calc
      _ ≤ Q * ((S.n : ℝ) + 1) ^ degree := hq
      _ ≤ Q * (K₀ * S.ε ^ (-2 * B.Hhi)) ^ degree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1 _) hQ
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (S.ε ^ (-2 * B.Hhi)) degree,
          ← Real.rpow_mul he.le]
        rw [show (-2 * B.Hhi) * (degree : ℝ) = -2 * (degree : ℝ) * B.Hhi by ring]
        ring
  have hq2 : (q : ℝ) ^ 2 ≤
      (Q * K₀ ^ degree) ^ 2 * S.ε ^ (-4 * (degree : ℝ) * B.Hhi) := by
    calc
      _ ≤ ((Q * K₀ ^ degree) * S.ε ^ (-2 * (degree : ℝ) * B.Hhi)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq' _
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (S.ε ^ (-2 * (degree : ℝ) * B.Hhi)) 2,
          ← Real.rpow_mul he.le]
        rw [show (-2 * (degree : ℝ) * B.Hhi) * (2 : ℕ) =
          -4 * (degree : ℝ) * B.Hhi by norm_num; ring]
  have hupper : S.ε ^ P * Eoriginal ≤
      C * S.ε ^ (-((4 * (degree : ℝ) + 2) * B.Hhi)) * m := by
    calc
      _ ≤ Moriginal := hfloor
      _ ≤ Cmass * (q : ℝ) ^ 2 * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 := hM
      _ ≤ Cmass * ((Q * K₀ ^ degree) ^ 2 * S.ε ^ (-4 * (degree : ℝ) * B.Hhi)) *
          (Cb * (K₀ * S.ε ^ (-2 * B.Hhi)) * m) := by
        gcongr
        exact (hbin S hS F O m hm hco).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hCb) hm)
      _ = C * (S.ε ^ (-4 * (degree : ℝ) * B.Hhi) * S.ε ^ (-2 * B.Hhi)) * m := by
        dsimp only [C]
        ring
      _ = _ := by
        rw [← Real.rpow_add he,
          show -4 * (degree : ℝ) * B.Hhi + (-2 * B.Hhi) =
            -((4 * (degree : ℝ) + 2) * B.Hhi) by ring]
  have hCε : C * S.ε ≤ 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hsmall
    nlinarith only [hh, he, hC]
  have hcancel : S.ε ^ ((4 * (degree : ℝ) + 2) * B.Hhi + 1) *
      S.ε ^ (-((4 * (degree : ℝ) + 2) * B.Hhi)) = S.ε := by
    rw [← Real.rpow_add he,
      show ((4 * (degree : ℝ) + 2) * B.Hhi + 1) +
        (-((4 * (degree : ℝ) + 2) * B.Hhi)) = 1 by ring, Real.rpow_one]
  calc
    _ = S.ε ^ ((4 * (degree : ℝ) + 2) * B.Hhi + 1) * (S.ε ^ P * Eoriginal) := by
      rw [← mul_assoc, ← Real.rpow_add he]
      congr 1
      ring
    _ ≤ S.ε ^ ((4 * (degree : ℝ) + 2) * B.Hhi + 1) *
        (C * S.ε ^ (-((4 * (degree : ℝ) + 2) * B.Hhi)) * m) :=
      mul_le_mul_of_nonneg_left hupper (Real.rpow_pos_of_pos he _).le
    _ = (C * S.ε) * m := by
      calc
        _ = C * (S.ε ^ ((4 * (degree : ℝ) + 2) * B.Hhi + 1) *
          S.ε ^ (-((4 * (degree : ℝ) + 2) * B.Hhi))) * m := by ring
        _ = _ := by rw [hcancel]
    _ ≤ m := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCε hm

/-- The literal two numerical subdivision tags satisfy the population
guard internally. A fixed outer alphabet `q₀` can contain the coefficient,
cap-shape and alignment marks chosen before the current winner. -/
theorem exists_selected_prepared_polynomial_mass_floor_precision
    (B : ClassBounds) (hB : B.Valid) (Cmass : ℝ) (q₀ : ℕ) (hmass : 0 ≤ Cmass) (P : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (Eoriginal Moriginal m : ℝ) (base : ℕ) (whole F : Finset (Fin S.n)) (O : Fin S.m),
      0 ≤ m → (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ m) →
      S.ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cmass * (q₀ * (Nat.log base whole.card + 1) ^ 2 : ℕ) ^ (2 : ℕ) *
        ‖S.pairing O (S.superpos F S.co)‖ ^ 2 →
      S.ε ^ (P + 10 * B.Hhi + 1) * Eoriginal ≤ m := by
  obtain ⟨ε₀, hε₀, hbin⟩ := exists_selected_polynomial_mass_floor_precision B hB Cmass (q₀ : ℝ) 2
    hmass (Nat.cast_nonneg _) P
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hsmall Eoriginal Moriginal m base whole F O hm hco hfloor hM
  have hlog : Nat.log base whole.card ≤ S.n :=
    (Nat.log_le_self _ _).trans (by simpa only [Fintype.card_fin] using Finset.card_le_univ whole)
  have hq : (q₀ * (Nat.log base whole.card + 1) ^ 2 : ℕ) ≤ q₀ * (S.n + 1) ^ 2 := by
    gcongr
  have hbound : ((q₀ * (Nat.log base whole.card + 1) ^ 2 : ℕ) : ℝ) ≤
      (q₀ : ℝ) * ((S.n : ℝ) + 1) ^ 2 := by exact_mod_cast hq
  have hmass' : Moriginal ≤ Cmass * ((q₀ * (Nat.log base whole.card + 1) ^ 2 : ℕ) : ℝ) ^ 2 *
      ‖S.pairing O (S.superpos F S.co)‖ ^ 2 := by
    simpa only [Nat.cast_pow] using hM
  have hh := hbin S hS hsmall Eoriginal Moriginal m
    (q₀ * (Nat.log base whole.card + 1) ^ 2) F O hm hco hfloor hmass' hbound
  norm_num only [Nat.cast_ofNat, mul_add, mul_one, mul_zero, add_zero] at hh
  convert hh using 1 <;> norm_num

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
