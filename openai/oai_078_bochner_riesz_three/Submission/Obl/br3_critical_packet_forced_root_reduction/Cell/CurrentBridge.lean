import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Repayment
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentComposition
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.GeometricSamples

/-!
# Bridges from the geometric cut family to the isotropic repayment

For the isotropic cut (`b_* = 0`) of the geometric cut family:

* `localSystem_frame`: the local site of an original site has local time
  `(c - C_r)/ε^r + 1/2`, local velocity `W - V_c` and local position
  `(Y - X_c - (c - C_r) V_c)/ε^r` (the frame equations of `iso_cut_repayment`);
* `localSystem_m_le`: local systems have at most the original number of sites;
* `localSystem_endDepth`: the local endpoint depth is the original one;
* `winningSystem_mass`: the selected (masked) system's mass is the squared pairing with the
  superposition of the selected atoms.
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
open Submission.Obl.br3_critical_packet_forced_root_reduction.PacketSystem

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H)

theorem localSystem_frame (j : GeometricIndex S r 0) (O : Fin S.m)
    (hO : geometricTag S r 0 O = j) :
    (F.localSystem j).c (geometricSite S r 0 j O) =
        frameTime (S.ε ^ r) (geometricAnchor S r 0 j) (S.c O) ∧
      (F.localSystem j).W (geometricSite S r 0 j O) = S.W O - geometricVelocity S r 0 j ∧
      (F.localSystem j).Y (geometricSite S r 0 j O) =
        (S.ε ^ r)⁻¹ • (S.Y O - geometricPosition S r 0 j -
          (S.c O - geometricAnchor S r 0 j) • geometricVelocity S r 0 j) := by
  have hrec := geometricSite_recover S r 0 j O hO
  refine ⟨?_, ?_, ?_⟩
  · show nominalLocalTime (S.ε ^ r) (geometricAnchor S r 0 j)
      (S.c (fiberObservation (geometricTag S r 0) j (geometricSite S r 0 j O))) = _
    rw [hrec]
    rfl
  · show nominalLocalVelocity (S.ε ^ (0 : ℝ)) (geometricVelocity S r 0 j)
      (S.W (fiberObservation (geometricTag S r 0) j (geometricSite S r 0 j O))) = _
    rw [hrec]
    unfold nominalLocalVelocity
    rw [Real.rpow_zero, inv_one, one_smul]
  · show nominalLocalPosition (S.ε ^ (0 : ℝ)) (S.ε ^ r) (geometricAnchor S r 0 j)
      (geometricVelocity S r 0 j) (geometricPosition S r 0 j)
      (S.c (fiberObservation (geometricTag S r 0) j (geometricSite S r 0 j O)))
      (S.Y (fiberObservation (geometricTag S r 0) j (geometricSite S r 0 j O))) = _
    rw [hrec]
    unfold nominalLocalPosition
    rw [Real.rpow_zero, mul_one]

theorem localSystem_m_le (j : GeometricIndex S r 0) : (F.localSystem j).m ≤ S.m := by
  classical
  show (observationFiber (geometricTag S r 0) j).card ≤ S.m
  calc (observationFiber (geometricTag S r 0) j).card ≤ (Finset.univ : Finset (Fin S.m)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = S.m := by rw [Finset.card_univ, Fintype.card_fin]

theorem localSystem_eps (j : GeometricIndex S r 0) : (F.localSystem j).ε = S.ε := rfl

theorem localSystem_t (j : GeometricIndex S r 0) : (F.localSystem j).t = S.t - r := rfl

theorem localSystem_endDepth (hS : S.InClass B) (j : GeometricIndex S r 0) :
    endDepth (F.localSystem j) = (S.HP - S.t) / 2 := by
  unfold endDepth
  rw [F.localSystem_HP hS j, localSystem_t]
  ring

/-- The mass of a selected (masked) system. -/
theorem winningSystem_mass (Sl : PacketSystem) {q : ℕ} (tag : Fin Sl.n → Fin q) (c : Fin q)
    (O : Fin Sl.m) :
    (winningSystem Sl tag c).mass O =
      ‖Sl.pairing O (Sl.superpos (Finset.univ.filter (fun i => tag i = c)) Sl.co)‖ ^ 2 := by
  classical
  have hin : (winningSystem Sl tag c).input =
      Sl.superpos (Finset.univ.filter (fun i => tag i = c)) Sl.co := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.input_eq_superpos]
    funext v
    simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.superpos]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    show (if i ∈ Finset.univ.filter (fun i => tag i = c) then Sl.co i else 0) * _ = _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs
    · rfl
    · simp
  show ‖(winningSystem Sl tag c).pairing O (winningSystem Sl tag c).input‖ ^ 2 = _
  rw [hin]
  rfl

/-- The local frequency is `ε^{-(H_P - r)}`; it is at least `2` once `(H_P - r) ℓ ≥ log 2`. -/
theorem localSystem_lam_ge_two (hS : S.InClass B) (j : GeometricIndex S r 0)
    (hlog : Real.log 2 ≤ (S.HP - r) * S.ℓ) : 2 ≤ (F.localSystem j).lam := by
  have hε := hS.1
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hloc : (F.localSystem j).lam = S.lam * S.ε ^ r := by
    show S.lam * (S.ε ^ r * (S.ε ^ (0 : ℝ)) ^ 2) = _
    rw [Real.rpow_zero, one_pow, mul_one]
  rw [hloc]
  have hpos : 0 < S.lam * S.ε ^ r := mul_pos hlam (Real.rpow_pos_of_pos hε r)
  have hlog' : Real.log (S.lam * S.ε ^ r) = (S.HP - r) * S.ℓ := by
    rw [Real.log_mul hlam.ne' (Real.rpow_pos_of_pos hε r).ne',
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_lam_eq hS, Real.log_rpow hε,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
    ring
  have := Real.exp_le_exp.mpr (hlog.trans_eq hlog'.symm)
  rwa [Real.exp_log (by norm_num), Real.exp_log hpos] at this

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
