-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/AssignedCellEntropy.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.RootPacking
import Submission.Lib.BR3PacketCut.IntersectionEntropy
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere
import Submission.Obl.br3_packet_preliminary_rate.Cells

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

/-- The four actual root coordinates. -/
def rootColumns (v x : E2) : Fin 4 → ℝ := ![v 0, v 1, x 0, x 1]

/-- An assigned root cap determines its isotropic cell at its broad
scale up to a fixed four-coordinate list. The assigned label is already a
function of the source atom, so the other reconstruction cost is zero.
Both statements hold under arbitrary biased full-sample laws. -/
theorem assigned_cell_entropy_of_root_caps
    {Ω T A M : Type*} [Fintype Ω] [Fintype T] [Fintype A] [Fintype M]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (atom : Ω → T) (assign : T → A) (cell : T → M) (V X : T → E2)
    (D : A → Aperture) (index : M → Fin 4 → ℤ) (hinj : Function.Injective index)
    {ε j : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hindex : ∀ ω k, index (cell (atom ω)) k = ⌊rootColumns (V (atom ω)) (X (atom ω)) k / ε ^ j⌋)
    (hshape : ∀ ω, 0 < p ω → j ≤ (D (assign (atom ω))).b ∧
      (D (assign (atom ω))).b ≤ (D (assign (atom ω))).a)
    (hgeom : ∀ ω, 0 < p ω →
      InRect (D (assign (atom ω))).U (D (assign (atom ω))).z
        (ε ^ (D (assign (atom ω))).b) (ε ^ (D (assign (atom ω))).a) (V (atom ω)) ∧
      InRect (D (assign (atom ω))).U (D (assign (atom ω))).w
        (ε ^ (D (assign (atom ω))).b) (ε ^ (D (assign (atom ω))).a) (X (atom ω))) :
    conditional (tableMeasure p) (fun ω => cell (atom ω)) (fun ω => assign (atom ω)) +
      conditional (tableMeasure p) (fun ω => assign (atom ω))
        (fun ω => (atom ω, cell (atom ω))) ≤ 4 * Real.log 9 := by
  classical
  have hpPositive : 0 < ∑ ω, p ω := by rw [hsum]; norm_num
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp hpPositive
  haveI : Nonempty M := ⟨cell (atom ω₀)⟩
  haveI : MeasureTheory.IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hsum
  have hcoarse := Submission.Lib.BR3PacketCut.Information.conditional_grid_entropy_le
    (tableMeasure p) (fun ω => cell (atom ω)) (fun ω => assign (atom ω)) index hinj
    (fun ω => rootColumns (V (atom ω)) (X (atom ω)))
    (fun a => rootColumns (D a).z (D a).w) hε hε1
    (show (0 : ℝ) ≤ 0 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num) hindex ?_
  · have hzero : conditional (tableMeasure p) (fun ω => assign (atom ω))
        (fun ω => (atom ω, cell (atom ω))) = 0 := by
      have hpair := entropy_comp_injective (tableMeasure p)
        (show Measurable (fun ω => (atom ω, cell (atom ω))) from Measurable.of_discrete)
        (fun t : T × M => (assign t.1, t)) (fun _ _ heq => congrArg Prod.snd heq)
      simp only [Function.comp_def] at hpair
      unfold conditional
      rw [hpair, sub_self]
    rw [hzero, add_zero]
    convert hcoarse using 1 <;> norm_num
  · filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    intro k
    have hba := hshape ω hω
    have hb : ε ^ (D (assign (atom ω))).b ≤ ε ^ j :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 hba.1
    have ha : ε ^ (D (assign (atom ω))).a ≤ ε ^ j :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 (hba.1.trans hba.2)
    have hv := norm_sub_le_two_mul_of_inRect (D (assign (atom ω))).U
      (D (assign (atom ω))).z (V (atom ω)) (Real.rpow_pos_of_pos hε j).le hb ha (hgeom ω hω).1
    have hx := norm_sub_le_two_mul_of_inRect (D (assign (atom ω))).U
      (D (assign (atom ω))).w (X (atom ω)) (Real.rpow_pos_of_pos hε j).le hb ha (hgeom ω hω).2
    have hv0 := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm
      (V (atom ω) - (D (assign (atom ω))).z) 0).trans hv
    have hv1 := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm
      (V (atom ω) - (D (assign (atom ω))).z) 1).trans hv
    have hx0 := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm
      (X (atom ω) - (D (assign (atom ω))).w) 0).trans hx
    have hx1 := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm
      (X (atom ω) - (D (assign (atom ω))).w) 1).trans hx
    simp only [sub_zero]
    fin_cases k
    · exact hv0
    · exact hv1
    · exact hx0
    · exact hx1

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
