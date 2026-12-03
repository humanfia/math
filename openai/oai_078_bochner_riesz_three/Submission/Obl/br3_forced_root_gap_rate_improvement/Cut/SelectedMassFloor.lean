import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SourcePrecision
import Submission.Obl.br3_packet_preliminary_rate.BoxBessel

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical

namespace PacketSystem

/-- A selected coefficient mass bin has a fixed floor relative to the
ORIGINAL synthesis energy. The winner count need only satisfy its already
absorbed logarithmic tag bound `q <= eps^-1`. The proof uses the actual
one-site Bessel estimate and native colored source count. -/
theorem exists_selected_mass_floor_precision (B : ClassBounds) (hB : B.Valid)
    {Cmass : ℝ} (hCmass : 0 ≤ Cmass) (P : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (Eoriginal Moriginal : ℝ) (q : ℕ) (F : Finset (Fin S.n)) (O : Fin S.m) (m : ℝ),
      0 ≤ m → S.ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cmass * (q : ℝ) ^ 2 * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 →
      (q : ℝ) ≤ S.ε ^ (-(1 : ℝ)) → (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ m) →
      S.ε ^ (P + 2 * B.Hhi + 3) * Eoriginal ≤ m := by
  obtain ⟨Cb, hCb, hBessel⟩ :=
    Submission.Obl.br3_packet_preliminary_rate.boxBessel_of_valid B hB
  let K := (B.J : ℝ) * (10 * B.R) ^ 4
  let C := Cmass * Cb * K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨1 / (C + 1), by positivity, ?_⟩
  intro S hS hsmall Eoriginal Moriginal q F O m hm hfloor hwin hq hcoeff
  have he := hS.1
  have hmass : ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤ Cb * ((S.n : ℝ) * m) := by
    have hb := hBessel S hS (S.box (S.c O)) {O} (by simp) F S.co
    simp only [Finset.sum_singleton] at hb
    have hE : (∑ i ∈ F, ‖S.co i‖ ^ 2) ≤ (S.n : ℝ) * m := by
      calc
        _ ≤ ∑ _i ∈ F, m := Finset.sum_le_sum (fun i hi => hcoeff i hi)
        _ = (F.card : ℝ) * m := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show F.card ≤ S.n by simpa using F.card_le_univ)) hm
    exact hb.trans (mul_le_mul_of_nonneg_left hE hCb)
  have hn : (S.n : ℝ) ≤ K * S.ε ^ (-2 * B.Hhi) := card_source_polynomial hB hS
  have hmassN : ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤
      Cb * ((K * S.ε ^ (-2 * B.Hhi)) * m) :=
    hmass.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hm) hCb)
  have hq2 : (q : ℝ) ^ 2 ≤ S.ε ^ (-(2 : ℝ)) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2
    have heq : (S.ε ^ (-(1 : ℝ))) ^ 2 = S.ε ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast (S.ε ^ (-(1 : ℝ))) 2, ← Real.rpow_mul he.le]
      norm_num
    rwa [heq] at hh
  have hbound : S.ε ^ P * Eoriginal ≤ C * S.ε ^ (-(2 * B.Hhi + 2)) * m := by
    calc
      _ ≤ Moriginal := hfloor
      _ ≤ Cmass * (q : ℝ) ^ 2 * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 := hwin
      _ ≤ Cmass * (S.ε ^ (-(2 : ℝ))) * (Cb * ((K * S.ε ^ (-2 * B.Hhi)) * m)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq2 hCmass) hmassN
          (sq_nonneg _) (mul_nonneg hCmass (Real.rpow_pos_of_pos he _).le)
      _ = _ := by
        have hp : S.ε ^ (-(2 : ℝ)) * S.ε ^ (-2 * B.Hhi) =
            S.ε ^ (-(2 * B.Hhi + 2)) := by rw [← Real.rpow_add he]; congr 1; ring
        dsimp only [C]
        calc
          _ = (Cmass * Cb * K) *
              (S.ε ^ (-(2 : ℝ)) * S.ε ^ (-2 * B.Hhi)) * m := by ring
          _ = _ := by rw [hp]
  have hCε : C * S.ε ≤ 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hsmall
    nlinarith only [hh, he, hC]
  calc
    _ = S.ε ^ (2 * B.Hhi + 3) * (S.ε ^ P * Eoriginal) := by
      rw [← mul_assoc, ← Real.rpow_add he]
      congr 1
      ring
    _ ≤ S.ε ^ (2 * B.Hhi + 3) * (C * S.ε ^ (-(2 * B.Hhi + 2)) * m) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_pos_of_pos he _).le
    _ = (C * S.ε) * m := by
      have hp : S.ε ^ (2 * B.Hhi + 3) * S.ε ^ (-(2 * B.Hhi + 2)) = S.ε := by
        rw [← Real.rpow_add he]
        convert Real.rpow_one S.ε using 1 <;> ring
      calc
        _ = C * (S.ε ^ (2 * B.Hhi + 3) * S.ε ^ (-(2 * B.Hhi + 2))) * m := by ring
        _ = _ := by rw [hp]
    _ ≤ m := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCε hm

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
