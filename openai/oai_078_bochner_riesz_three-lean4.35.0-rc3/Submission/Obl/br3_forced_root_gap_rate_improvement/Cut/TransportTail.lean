-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransportTail.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TransportCells
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.Cap.MixedEntry
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootCoarseMass

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Actual transported-position decay for an original source atom. The
source support radius is the class radius, with no special unit-window
normalization and no lower frequency cutoff. -/
theorem exists_transport_entry_bound (B : ClassBounds) (hB : B.Valid) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (O : Fin S.m) (i : Fin S.n) (T : ℝ), 1 ≤ T →
      (¬ NearCell S.ρt (2 * B.R + 1) (transportCell S O).2.1 (S.V i) ∨
        T * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖) →
      ‖S.pairing O (S.atom i)‖ ≤ C / T ^ (N + 3) := by
  have hR : 0 ≤ B.R := zero_le_one.trans hB.2.2.2.2.1
  obtain ⟨A₀, hA₀, hAgevrey⟩ := hB.2.2.2.2.2.2
  obtain ⟨C, hC, hentry⟩ := SourceTail.Cap.MixedEntry.exists_kernel_bound B.R B.R
    B.a₀ B.a₁ A₀ hR hR hB.1 hA₀ B.M B.M N
  refine ⟨C, hC, ?_⟩
  intro S hS O i T hT hfar
  have hs := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have ht : 0 ≤ S.t := hB.2.1.le.trans hS.2.2.2.2.2.1
  have hsρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS ht
  have hs1 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_one hS
  have hlam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS
  have hp := inClass_phase hS
  have hphase : br3_restricted_root_packet_bounds.IsRootPhase
      B.a₀ B.a₁ A₀ S.σ S.ζ S.Φ :=
    ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      fun j q => (hp.2.2.2.2.2.1 j q).trans (hAgevrey j), hp.2.2.2.2.2.2⟩
  have hscale : S.lam * S.ρ0 ^ 2 = 1 := by
    rw [rho0_sq hS, mul_inv_cancel₀ hlam.ne']
  have ha := inClass_atomWindow hS i
  have ho := inClass_siteWindow hS O
  have h := hentry S.lam hlam S.σ hp.1 S.ζ S.Φ hphase (1 / 2) (S.c O)
    (by constructor <;> norm_num) ho.1 S.ρ0 S.ρt hs hs1 hsρ hscale
    (S.V i) (S.X i) (S.W O) (S.Y O) (S.η i) (S.ψ O)
    ha.1 ha.2.1 ho.2.2.1 ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
    ⟨ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2⟩
  have hpair : SourceTail.Cap.MixedEntry.pairing S.Φ S.lam (1 / 2) (S.c O)
      S.ρ0 S.ρt (S.V i) (S.X i) (S.W O) (S.Y O) (S.η i) (S.ψ O) =
      S.pairing O (S.atom i) := by
    simp only [SourceTail.Cap.MixedEntry.pairing,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.atom, modelAtom,
      Complex.ofReal_inv]
  rw [hpair] at h
  by_cases hn : ‖S.V i - S.W O‖ ≤ 2 * B.R * S.ρt
  · rw [ite_eq_left hn] at h
    have hd : T * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ := by
      rcases hfar with hv | hd
      · exfalso
        apply hv
        have hc := nearCell_cellIdx S.ρt (S.W O)
        have hcoord (j : Fin 2) : |S.V i j - S.W O j| ≤ 2 * B.R * S.ρt :=
          (abs_coord_sub_le LinearIsometry.id (S.V i) (S.W O) j).trans hn
        have hnear := nearCell_of_coord_sub_le hρ hc (hcoord 0) (hcoord 1)
        exact ⟨hnear.1.trans (by nlinarith), hnear.2.trans (by nlinarith)⟩
      · exact hd
    have hden : T ≤ 1 + ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ / S.ρ0 := by
      have hh := (le_div_iff₀ hs).mpr hd
      linarith
    have hq : S.ρ0 / S.ρt ≤ 1 := (div_le_one hρ).mpr hsρ
    have hCq : C * (S.ρ0 / S.ρt) ≤ C := by nlinarith
    exact h.trans (div_le_div₀ (by positivity) hCq (by positivity)
      (pow_le_pow_left₀ (by linarith : 0 ≤ T) hden _))
  · rw [ite_eq_right hn] at h
    exact h.trans (by positivity)

/-- Failure of the finer transported-cell test gives source-scale
transport displacement. A time-box correction costs only O(s), because
its length is at most (s/rho)^2. -/
theorem transportContrib_far {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) (ht : 0 ≤ S.t) {O : Fin S.m} {i : Fin S.n} {T : ℝ}
    (hnot : ¬(NearCell S.ρt (2 * B.R + 1) (transportCell S O).2.1 (S.V i) ∧
      NearCell S.ρ0 (T + 4 * B.R + 4) (transportCell S O).2.2
        (S.X i + (S.boxCenter (transportCell S O).1 - (1 / 2 : ℝ)) • S.V i))) :
    ¬ NearCell S.ρt (2 * B.R + 1) (transportCell S O).2.1 (S.V i) ∨
      T * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ := by
  classical
  by_cases hv : NearCell S.ρt (2 * B.R + 1) (transportCell S O).2.1 (S.V i)
  · right
    have hx := fun h => hnot ⟨hv, h⟩
    have hs := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
    have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
    have hsρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS ht
    have hR : 0 ≤ B.R := (norm_nonneg (S.W O)).trans (inClass_siteWindow hS O).2.1
    obtain ⟨j, hj⟩ := NearCell.exists_coord_far hs hx (nearCell_cellIdx S.ρ0 (S.refPos O))
    have hvel : ‖S.V i - S.W O‖ ≤ (4 * B.R + 3) * S.ρt := by
      have hc := nearCell_cellIdx S.ρt (S.W O)
      calc
        _ ≤ |(S.V i - S.W O) 0| + |(S.V i - S.W O) 1| := norm_le_abs_add_abs _
        _ ≤ (2 * B.R + 1 + 1 / 2) * S.ρt + (2 * B.R + 1 + 1 / 2) * S.ρt :=
          add_le_add (NearCell.coord_sub_le hρ hv hc 0) (NearCell.coord_sub_le hρ hv hc 1)
        _ = _ := by ring
    have htime := abs_sub_boxCenter_le hS (inClass_siteWindow hS O).1
    have hratio : (S.ρ0 / S.ρt) ^ 2 * S.ρt ≤ S.ρ0 := by
      calc
        _ = (S.ρ0 / S.ρt) * S.ρ0 := by field_simp
        _ ≤ 1 * S.ρ0 := mul_le_mul_of_nonneg_right ((div_le_one hρ).mpr hsρ) hs.le
        _ = _ := one_mul _
    have hcorr : ‖(S.boxCenter (S.box (S.c O)) - S.c O) • (S.V i - S.W O)‖ ≤
        (4 * B.R + 3) * S.ρ0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      calc
        _ ≤ (S.ρ0 / S.ρt) ^ 2 * ((4 * B.R + 3) * S.ρt) :=
          mul_le_mul htime hvel (norm_nonneg _) (sq_nonneg _)
        _ = (4 * B.R + 3) * ((S.ρ0 / S.ρt) ^ 2 * S.ρt) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by linarith)
    have hid : S.X i + (S.boxCenter (S.box (S.c O)) - (1 / 2 : ℝ)) • S.V i - S.refPos O =
        -(S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i) +
          (S.boxCenter (S.box (S.c O)) - S.c O) • (S.V i - S.W O) := by
      unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos
      module
    have hnorm := norm_le_abs_add_abs (S.X i +
      (S.boxCenter (S.box (S.c O)) - (1 / 2 : ℝ)) • S.V i - S.refPos O)
    have hjnorm := abs_coord_le_norm (S.X i +
      (S.boxCenter (S.box (S.c O)) - (1 / 2 : ℝ)) • S.V i - S.refPos O) j
    rw [hid] at hjnorm
    have htriangle := norm_add_le
      (-(S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i))
      ((S.boxCenter (S.box (S.c O)) - S.c O) • (S.V i - S.W O))
    rw [norm_neg] at htriangle
    have hj' : (T + 4 * B.R + 4 - 1 / 2) * S.ρ0 <
        |(S.X i + (S.boxCenter (S.box (S.c O)) - (1 / 2 : ℝ)) • S.V i - S.refPos O) j| := by
      simpa only [PiLp.sub_apply, transportCell] using hj
    rw [hid] at hj'
    linarith
  · exact Or.inl hv

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
