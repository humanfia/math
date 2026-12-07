-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/TimeBoxes.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/TimeBoxes.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Systems
import Submission.Lib.BR3PacketAssembly.TimeBoxes

/-! The shared time-box geometry is now ACCEPTED in BR3PacketAssembly.
These reducible views preserve the existing physical interfaces while
importing the accepted proofs. The native PacketSystem bridge below is own.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TimeBoxes

noncomputable abbrev exponent (e t : ℝ) : ℕ :=
  Submission.Lib.BR3PacketAssembly.TimeBoxes.exponent e t
noncomputable abbrev box (n : ℕ) (x : ℝ) : ℤ :=
  Submission.Lib.BR3PacketAssembly.TimeBoxes.box n x
noncomputable abbrev center (n : ℕ) (k : ℤ) : ℝ :=
  Submission.Lib.BR3PacketAssembly.TimeBoxes.center n k

theorem box_bounds (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ box n x ∧ box n x < (2 : ℤ) ^ n ∧
      (box n x : ℝ) ≤ x * (2 : ℝ) ^ n ∧
      x * (2 : ℝ) ^ n ≤ (box n x : ℝ) + 1 :=
  Submission.Lib.BR3PacketAssembly.TimeBoxes.box_bounds n hx

theorem center_mem (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    center n (box n x) ∈ Set.Icc (0 : ℝ) 1 :=
  Submission.Lib.BR3PacketAssembly.TimeBoxes.center_mem n hx

theorem dist_center_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - center n (box n x)| ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ n :=
  Submission.Lib.BR3PacketAssembly.TimeBoxes.dist_center_le n hx

theorem width_le {e : ℝ} (he : 0 < e) (t : ℝ) :
    1 / (2 : ℝ) ^ exponent e t ≤ e ^ t :=
  Submission.Lib.BR3PacketAssembly.TimeBoxes.width_le he t

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TimeBoxes

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketSystem

/-- The literal dyadic reference center always obeys the natural shear bound,
including the closed final time box. -/
theorem box_anchor_natural (S : PacketSystem) (he : 0 < S.ε) (hlam : 0 < S.lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |S.boxCenter (S.box x) - x| * S.ρt ≤ S.σt := by
  have hdist : |S.boxCenter (S.box x) - x| ≤ S.ε ^ S.t := by
    calc
      _ = |x - S.boxCenter (S.box x)| := abs_sub_comm _ _
      _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ S.nt := TimeBoxes.dist_center_le S.nt hx
      _ ≤ 1 / (2 : ℝ) ^ S.nt :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := TimeBoxes.width_le he S.t
  have hscale : S.ε ^ S.t * S.ρt = S.σt := by
    dsimp [ρt, σt]
    rw [mul_left_comm, ← Real.rpow_add he]
    congr 2
    ring
  have hρ : 0 < S.ρt :=
    mul_pos (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos he _)
  exact (mul_le_mul_of_nonneg_right hdist hρ.le).trans_eq hscale

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketSystem
