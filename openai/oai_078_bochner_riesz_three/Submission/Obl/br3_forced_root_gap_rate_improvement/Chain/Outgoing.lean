import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Resampled

/-!
# The outgoing key of a cut is the next state's incoming key

A cut from time `t` to `r = t - 2h` buffers every possible earlier contributor at the
grid label `bufferedKey S C r u_t j` of the current site (`ExtendedLaw.
exists_physical_buffered_event`).  At the next state the contributor is a site of an
earlier system at time `r`, sitting at the time-box center of depth `r`; its incoming key
is `bufferedKey S' C S'.t ((H_P - r)/2 - h) j` of its own time, velocity and position.
`outgoing_key_eq` shows that the two labels coincide (same `ε`, same `C`, same shift), and
`outgoing_depth` that the depths agree: `(H_P - r)/2 - h = (H_P - t)/2`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open Submission.Lib.BR3PacketAssembly
open Submission.Lib.BR3PacketCut (complexColumnGrid transportBufferWidth)

theorem timeBox_le (n : ℕ) (x : ℝ) : TimeBoxes.box n x ≤ (2 : ℤ) ^ n - 1 := min_le_right _ _

/-- A box center lies in its own box. -/
theorem timeBox_center {n : ℕ} {k : ℤ} (hk : k ≤ (2 : ℤ) ^ n - 1) :
    TimeBoxes.box n (TimeBoxes.center n k) = k := by
  unfold TimeBoxes.box TimeBoxes.center
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : ((k : ℝ) + 1 / 2) / 2 ^ n * 2 ^ n = k + 1 / 2 := by field_simp
  rw [h3]
  have hfl : ⌊(k : ℝ) + 1 / 2⌋ = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [hfl]
  exact min_eq_left hk

/-- The time-box center at depth `r` is idempotent (for systems with the same `ε`). -/
theorem earlierCenter_earlierCenter (S S' : PacketSystem) (hε : S'.ε = S.ε) (r c : ℝ) :
    PacketSystem.earlierCenter S' r (PacketSystem.earlierCenter S r c) =
      PacketSystem.earlierCenter S r c := by
  unfold PacketSystem.earlierCenter PacketSystem.earlierBox
  rw [hε, timeBox_center (timeBox_le _ _)]

/-- At a time-box center the buffered key is the grid label of the velocity and the
position themselves. -/
theorem bufferedKey_at_center (S S' : PacketSystem) (hε : S'.ε = S.ε) (C r u : ℝ)
    (j : Fin 16) (c : ℝ) (W Y : E2) :
    PacketSystem.bufferedKey S' C r u j (PacketSystem.earlierCenter S r c) W Y =
      (PacketSystem.earlierCenter S r c,
        complexColumnGrid (transportBufferWidth S.ε C r u) j (planeComplex W)
          (planeComplex Y)) := by
  unfold PacketSystem.bufferedKey PacketSystem.earlierPosition
  rw [earlierCenter_earlierCenter S S' hε, sub_self, zero_smul, add_zero, hε]

/-- **The outgoing key.** A contributor buffered at the label of a current site (time
`cT` the site's box center at depth `r`, velocity `VT`, position `YT` at time `cT`) has, as
a site of an earlier system at time `r` with the same `ε`, the incoming key equal to the
current site's buffered label. -/
theorem outgoing_key_eq {S S' : PacketSystem} (hε : S'.ε = S.ε) {r : ℝ} (ht : S'.t = r)
    {C u : ℝ} {j : Fin 16} {cT c : ℝ} {VT YT W Y : E2}
    (hc : cT = PacketSystem.earlierCenter S r c)
    (hbuf : (cT, complexColumnGrid (transportBufferWidth S.ε C r u) j (planeComplex VT)
        (planeComplex YT)) = PacketSystem.bufferedKey S C r u j c W Y) :
    PacketSystem.bufferedKey S' C S'.t u j cT VT YT = PacketSystem.bufferedKey S C r u j c W Y := by
  rw [ht, hc, bufferedKey_at_center S S' hε, ← hc]
  exact hbuf

/-- The incoming depth of the next state is the buffer depth of the cut. -/
theorem outgoing_depth {HP t r h : ℝ} (hr : r = t - 2 * h) :
    (HP - r) / 2 - h = (HP - t) / 2 := by
  rw [hr]; ring

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
