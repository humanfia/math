-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/LineCoarseningEntropy.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineGridCoarsening

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

/-- The rounded faithful line label has a derived conditional list from
the original aperture. The frame and time are known from that aperture;
only four bounded integer prediction errors are charged. Distinct grid
offsets at different times do not add an entropy cost. -/
theorem line_coarsening_conditional_entropy
    {Ω D Q Clock : Type*} [Fintype Ω] [Fintype D] [Fintype Q]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (oldD : Ω → D) (coarse : Ω → Q) (V X : Ω → E2)
    (clock : D → Clock) (ov ox : Clock → E2)
    (frame : D → E2 →ₗᵢ[ℝ] E2) (zv zx : D → E2)
    (decode : Q → Clock × RootNormalLabel) (hdecodeInj : Function.Injective decode)
    {Av Ax Bv Bx C : ℝ} (hAv : 0 < Av) (hAx : 0 < Ax)
    (hAvBv : Av ≤ Bv) (hAxBx : Ax ≤ Bx) (hC : 0 ≤ C)
    (hdecode : ∀ ω, 0 < p ω → decode (coarse ω) =
      (clock (oldD ω), lineNormalLabel Bv Av Bx Ax (ov (clock (oldD ω)))
        (ox (clock (oldD ω))) (frame (oldD ω))
        (lineGridKey Av Ax (ov (clock (oldD ω))) (ox (clock (oldD ω))) (V ω) (X ω))))
    (hgeometry : ∀ ω, 0 < p ω →
      InRect (frame (oldD ω)) (zv (oldD ω)) (C * Bv) (C * Av) (V ω) ∧
      InRect (frame (oldD ω)) (zx (oldD ω)) (C * Bx) (C * Ax) (X ω)) :
    conditional (tableMeasure p) coarse oldD ≤ 4 * Real.log (2 * ⌈C + 3⌉₊ + 1 : ℕ) := by
  classical
  have hpPositive : 0 < ∑ ω, p ω := by rw [hsum]; norm_num
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp hpPositive
  haveI : Nonempty Q := ⟨coarse ω₀⟩
  haveI : MeasureTheory.IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hsum
  let N := ⌈C + 3⌉₊
  have hN : C + 3 ≤ (N : ℝ) := Nat.le_ceil _
  let index (q : Q) := rootNormalIndex (decode q).2
  let known (q : Q) := ((decode q).1, (decode q).2.1)
  let recover (d : D) := (clock d, frame d)
  let predict (d : D) : Fin 4 → ℤ :=
    ![Tags.roundIdx Bv ((frame d (zv d)) 0), Tags.roundIdx Av ((frame d (zv d)) 1),
      Tags.roundIdx Bx ((frame d (zx d)) 0), Tags.roundIdx Ax ((frame d (zx d)) 1)]
  have hinj : Function.Injective (fun q : Q => (known q, index q)) := by
    intro q q' heq
    have ht := congrArg (fun v : (Clock × (E2 →ₗᵢ[ℝ] E2)) × (Fin 4 → ℤ) => v.1.1) heq
    have hf := congrArg (fun v : (Clock × (E2 →ₗᵢ[ℝ] E2)) × (Fin 4 → ℤ) => v.1.2) heq
    have hi := congrArg Prod.snd heq
    exact hdecodeInj (Prod.ext ht (rootNormalIndex_frame_injective (Prod.ext hf hi)))
  have hknown : ∀ᵐ ω ∂tableMeasure p, known (coarse ω) = recover (oldD ω) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    simp only [known, hdecode ω hω, lineNormalLabel, recover]
  have herror : ∀ᵐ ω ∂tableMeasure p, ∀ k,
      |index (coarse ω) k - predict (oldD ω) k| ≤ (N : ℤ) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    have hv0 := shifted_midpoint_roundIdx_difference_le hAv hAvBv hC (frame (oldD ω))
      (ov (clock (oldD ω))) (V ω) (zv (oldD ω)) 0 (hgeometry ω hω).1.1
    have hv1 := shifted_midpoint_roundIdx_difference_le hAv le_rfl hC (frame (oldD ω))
      (ov (clock (oldD ω))) (V ω) (zv (oldD ω)) 1 (hgeometry ω hω).1.2
    have hx0 := shifted_midpoint_roundIdx_difference_le hAx hAxBx hC (frame (oldD ω))
      (ox (clock (oldD ω))) (X ω) (zx (oldD ω)) 0 (hgeometry ω hω).2.1
    have hx1 := shifted_midpoint_roundIdx_difference_le hAx le_rfl hC (frame (oldD ω))
      (ox (clock (oldD ω))) (X ω) (zx (oldD ω)) 1 (hgeometry ω hω).2.2
    intro k
    simp only [index, hdecode ω hω, rootNormalIndex, lineNormalLabel, lineGridKey, predict]
    fin_cases k
    · exact_mod_cast hv0.trans hN
    · exact_mod_cast hv1.trans hN
    · exact_mod_cast hx0.trans hN
    · exact_mod_cast hx1.trans hN
  have hbound := Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label
    (tableMeasure p) coarse oldD index known recover hinj hknown predict N herror
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using hbound

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
