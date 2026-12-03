-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransportGeometry.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TransportCells
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SourcePrecision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- The finer contributors lie in actual doubled endpoint rectangles
whenever their separate velocity and transported-position errors fit. -/
theorem transportContrib_mem_doubled_rect {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {O : Fin S.m} {D : Aperture} (hadm : S.Admissible D)
    (hcomp : S.Compat O D) {rv rx : ℝ} {i : Fin S.n}
    (hi : i ∈ transportContrib S rv rx (transportCell S O))
    (hvscale : (2 * rv + 1) * S.ρt ≤ S.ε ^ D.a)
    (hxscale : (2 * rx + 1) * S.ρ0 ≤ S.ε ^ (D.a + S.t)) :
    InRect D.U D.z (2 * S.ε ^ D.b) (2 * S.ε ^ D.a) (S.V i) ∧
      InRect D.U D.w (2 * S.ε ^ (D.b + S.t)) (2 * S.ε ^ (D.a + S.t))
        (S.X i + (S.boxCenter D.k - (1 / 2 : ℝ)) • S.V i) := by
  obtain ⟨hV, hX⟩ := transportContrib_distance_le hS hi
  rw [hcomp.1] at hX
  have hab : S.ε ^ D.a ≤ S.ε ^ D.b :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hadm.2.1
  have hab' : S.ε ^ (D.a + S.t) ≤ S.ε ^ (D.b + S.t) :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith [hadm.2.1])
  have near (x y z : E2) (j : Fin 2) (w : ℝ)
      (hxy : ‖x - y‖ ≤ w) (hy : |(D.U (y - z)) j| ≤ w) :
      |(D.U (x - z)) j| ≤ 2 * w := by
    have heq : x - z = (x - y) + (y - z) := by module
    rw [heq, map_add]
    calc
      _ ≤ |(D.U (x - y)) j| + |(D.U (y - z)) j| := abs_add_le _ _
      _ ≤ ‖D.U (x - y)‖ + w := add_le_add (abs_coord_le_norm _ j) hy
      _ = ‖x - y‖ + w := by rw [D.U.norm_map]
      _ ≤ _ := by linarith
  exact ⟨⟨near _ _ _ 0 _ (hV.trans (hvscale.trans hab)) hcomp.2.1.1,
      near _ _ _ 1 _ (hV.trans hvscale) hcomp.2.1.2⟩,
    near _ _ _ 0 _ (hX.trans (hxscale.trans hab')) hcomp.2.2.1,
    near _ _ _ 1 _ (hX.trans hxscale) hcomp.2.2.2⟩

/-- The standard off-boundary margin suffices for the finer transported
cells. One precision threshold precedes all systems and aperture depths. -/
theorem exists_transport_geometry_precision (B : ClassBounds) (hR : 0 ≤ B.R)
    {δ μ : ℝ} (hδ : 0 < δ) (hδμ : δ < μ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → 0 ≤ S.t → S.ε < ε₀ →
      ∀ a : ℝ, a + S.t + μ ≤ S.HP / 2 →
        (4 * B.R + 3) * S.ρt ≤ S.ε ^ a ∧
        (2 * (S.ε ^ (-δ) + 4 * B.R + 4) + 1) * S.ρ0 ≤ S.ε ^ (a + S.t) := by
  let C := 8 * B.R + 11
  let p := μ - δ
  have hp : 0 < p := by dsimp [p]; linarith
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨Real.exp ((-Real.log C) / p), Real.exp_pos _, ?_⟩
  intro S hS ht hε a ha
  let T := S.ε ^ (-δ)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
  have hlog := Real.log_lt_log hS.1 hε
  rw [Real.log_exp] at hlog
  have hlog' := (lt_div_iff₀ hp).mp hlog
  have hcost : C * S.ε ^ p ≤ 1 := by
    apply (Real.log_le_log_iff (mul_pos hC (Real.rpow_pos_of_pos hS.1 _)) zero_lt_one).mp
    rw [Real.log_one, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hS.1 _).ne',
      Real.log_rpow hS.1]
    nlinarith
  have hρ : S.ρt ≤ S.ε ^ (a + μ) := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_eq_rpow hS]
    exact Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith)
  have hs : S.ρ0 ≤ S.ε ^ (a + S.t + μ) := by
    rw [rho0_eq_eps_rpow hS]
    exact Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le ha
  have shrink (x y : ℝ) (hxy : x ≤ S.ε ^ (y + μ)) :
      C * T * x ≤ S.ε ^ y := by
    have heq : T * S.ε ^ (y + μ) = S.ε ^ p * S.ε ^ y := by
      dsimp [T]
      rw [← Real.rpow_add hS.1, ← Real.rpow_add hS.1]
      congr 1
      dsimp [p]
      ring
    calc
      _ ≤ C * (T * S.ε ^ (y + μ)) := by nlinarith [mul_pos hC (by positivity : 0 < T)]
      _ = (C * S.ε ^ p) * S.ε ^ y := by rw [heq]; ring
      _ ≤ S.ε ^ y := by nlinarith [Real.rpow_pos_of_pos hS.1 y]
  constructor
  · have hc : 4 * B.R + 3 ≤ C * T := by dsimp [C]; nlinarith
    exact (mul_le_mul_of_nonneg_right hc
      (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS).le).trans (shrink _ _ hρ)
  · have hc : 2 * (T + 4 * B.R + 4) + 1 ≤ C * T := by dsimp [C]; nlinarith
    exact (mul_le_mul_of_nonneg_right hc
      (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS).le).trans (shrink _ _ hs)

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
