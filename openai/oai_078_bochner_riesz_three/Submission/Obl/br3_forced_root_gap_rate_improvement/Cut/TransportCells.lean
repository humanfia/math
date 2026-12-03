-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransportCells.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ContributorTransportGeometry
import Submission.Obl.br3_packet_preliminary_rate.Counting

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Coarse velocity at the output scale, and transported position at the
source scale. The latter is finer than the root-position coarse grid. -/
noncomputable def transportCell (S : PacketSystem) (O : Fin S.m) :
    ℤ × (ℤ × ℤ) × (ℤ × ℤ) :=
  (S.box (S.c O), cellIdx S.ρt (S.W O), cellIdx S.ρ0 (S.refPos O))

/-- Original source atoms whose affine trajectory meets an enlarged
transported-position cell at its actual dyadic center. -/
noncomputable def transportContrib (S : PacketSystem) (rv rx : ℝ)
    (z : ℤ × (ℤ × ℤ) × (ℤ × ℤ)) : Finset (Fin S.n) := by
  classical
  exact Finset.univ.filter fun i => S.co i ≠ 0 ∧
    NearCell S.ρt rv z.2.1 (S.V i) ∧
    NearCell S.ρ0 rx z.2.2 (S.X i + (S.boxCenter z.1 - (1 / 2 : ℝ)) • S.V i)

theorem mem_transportContrib {S : PacketSystem} {rv rx : ℝ}
    {z : ℤ × (ℤ × ℤ) × (ℤ × ℤ)} {i : Fin S.n} :
    i ∈ transportContrib S rv rx z ↔ S.co i ≠ 0 ∧
      NearCell S.ρt rv z.2.1 (S.V i) ∧
      NearCell S.ρ0 rx z.2.2 (S.X i + (S.boxCenter z.1 - (1 / 2 : ℝ)) • S.V i) := by
  classical
  simp only [transportContrib, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The refined query preserves the exact time box. -/
theorem transportCell_time (S : PacketSystem) (O : Fin S.m) :
    (transportCell S O).1 = S.box (S.c O) := rfl

/-- Literal contributor geometry, with separate source and output scales. -/
theorem transportContrib_distance_le {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {O : Fin S.m} {rv rx : ℝ} {i : Fin S.n}
    (hi : i ∈ transportContrib S rv rx (transportCell S O)) :
    ‖S.V i - S.W O‖ ≤ (2 * rv + 1) * S.ρt ∧
    ‖S.X i + (S.boxCenter (S.box (S.c O)) - (1 / 2 : ℝ)) • S.V i - S.refPos O‖ ≤
      (2 * rx + 1) * S.ρ0 := by
  obtain ⟨-, hv, hx⟩ := mem_transportContrib.mp hi
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hs := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hv' := nearCell_cellIdx S.ρt (S.W O)
  have hx' := nearCell_cellIdx S.ρ0 (S.refPos O)
  constructor
  · calc
      _ ≤ |(S.V i - S.W O) 0| + |(S.V i - S.W O) 1| := norm_le_abs_add_abs _
      _ ≤ (rv + 1 / 2) * S.ρt + (rv + 1 / 2) * S.ρt :=
        add_le_add (NearCell.coord_sub_le hρ hv hv' 0) (NearCell.coord_sub_le hρ hv hv' 1)
      _ = _ := by ring
  · calc
      _ ≤ |(S.X i + (S.boxCenter (S.box (S.c O)) - (1 / 2 : ℝ)) • S.V i - S.refPos O) 0| +
          |(S.X i + (S.boxCenter (S.box (S.c O)) - (1 / 2 : ℝ)) • S.V i - S.refPos O) 1| :=
        norm_le_abs_add_abs _
      _ ≤ (rx + 1 / 2) * S.ρ0 + (rx + 1 / 2) * S.ρ0 :=
        add_le_add (NearCell.coord_sub_le hs hx hx' 0) (NearCell.coord_sub_le hs hx hx' 1)
      _ = _ := by ring

/-- Each original source atom predicts only polynomially many refined
queries at a fixed time; the estimate is independent of precision and of
both populations. -/
theorem card_transport_cells_le {S : PacketSystem} (s : Finset (Fin S.m))
    {rv rx : ℝ} (hv : 0 ≤ rv) (hx : 0 ≤ rx) (i : Fin S.n) (c : ℤ) :
    (((s.image (transportCell S)).filter
      (fun z => z.1 = c ∧ i ∈ transportContrib S rv rx z)).card : ℝ) ≤
      (2 * rv + 1) ^ 2 * (2 * rx + 1) ^ 2 := by
  classical
  let v := S.V i
  let x := S.X i + (S.boxCenter c - (1 / 2 : ℝ)) • S.V i
  let I (y h r : ℝ) := Finset.Icc ⌈y / h - 1 / 2 - r⌉ ⌊y / h - 1 / 2 + r⌋
  let F := (s.image (transportCell S)).filter
    (fun z => z.1 = c ∧ i ∈ transportContrib S rv rx z)
  have hcard : F.card ≤
      ((I (v 0) S.ρt rv ×ˢ I (v 1) S.ρt rv) ×ˢ
        (I (x 0) S.ρ0 rx ×ˢ I (x 1) S.ρ0 rx)).card := by
    apply Finset.card_le_card_of_injOn (fun z => z.2)
    · intro z hz
      obtain ⟨-, hztime, hzcontrib⟩ := Finset.mem_filter.mp hz
      obtain ⟨-, hV, hX⟩ := mem_transportContrib.mp hzcontrib
      rw [hztime] at hX
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Submission.Obl.br3_packet_preliminary_rate.PacketSystem.nearIdx_mem hV.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.nearIdx_mem hV.2⟩,
          Finset.mem_product.mpr ⟨Submission.Obl.br3_packet_preliminary_rate.PacketSystem.nearIdx_mem hX.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.nearIdx_mem hX.2⟩⟩
    · intro z hz z' hz' hh
      exact Prod.ext ((Finset.mem_filter.mp hz).2.1.trans
        (Finset.mem_filter.mp hz').2.1.symm) hh
  calc
    _ ≤ (((I (v 0) S.ρt rv ×ˢ I (v 1) S.ρt rv) ×ˢ
        (I (x 0) S.ρ0 rx ×ˢ I (x 1) S.ρ0 rx)).card : ℝ) := by exact_mod_cast hcard
    _ = ((I (v 0) S.ρt rv).card : ℝ) * (I (v 1) S.ρt rv).card *
        ((I (x 0) S.ρ0 rx).card * (I (x 1) S.ρ0 rx).card) := by
      simp only [Finset.card_product]; push_cast; ring
    _ ≤ (2 * rv + 1) * (2 * rv + 1) * ((2 * rx + 1) * (2 * rx + 1)) := by
      gcongr
      · exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.card_nearIdx_le _ hv
      · exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.card_nearIdx_le _ hv
      · exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.card_nearIdx_le _ hx
      · exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.card_nearIdx_le _ hx
    _ = _ := by ring

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
