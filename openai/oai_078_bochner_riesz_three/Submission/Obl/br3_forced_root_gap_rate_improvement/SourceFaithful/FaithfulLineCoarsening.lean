-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/FaithfulLineCoarsening.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineCoarseningEntropy
import Submission.Lib.BR3PacketAssembly.ResampledInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

/-- Construct the finite faithful coarsening of a two-column source
line. Resampling it conditional on the actual isotropic line cell makes
every positive new label faithful for the ENTIRE cell, and therefore for
the actual source line. Time and the exact old aperture frame are kept;
no atom label is appended to the new aperture. The explicit resampling
table preserves all old observables and the (cell, label) joint law. -/
theorem exists_faithful_line_coarsening
    {Ω D Cell Clock : Type} [Fintype Ω] [Fintype D] [Fintype Cell]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace Cell] [MeasurableSingletonClass Cell]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (oldD : Ω → D) (cell : Ω → Cell) (V X : Ω → E2) (clock : Ω → Clock)
    (clockD : D → Clock) (ov ox : Clock → E2)
    (frame : D → E2 →ₗᵢ[ℝ] E2) (zv zx : D → E2)
    {Av Ax Bv Bx C : ℝ} (hAv : 0 < Av) (hAx : 0 < Ax)
    (hAvBv : Av ≤ Bv) (hAxBx : Ax ≤ Bx) (hC : 0 ≤ C)
    (hclock : ∀ ω, 0 < p ω → clock ω = clockD (oldD ω))
    (hcell : ∀ ω ω', 0 < p ω → 0 < p ω' → cell ω = cell ω' →
      clock ω = clock ω' ∧
      lineGridKey Av Ax (ov (clock ω)) (ox (clock ω)) (V ω) (X ω) =
        lineGridKey Av Ax (ov (clock ω')) (ox (clock ω')) (V ω') (X ω'))
    (hgeometry : ∀ ω, 0 < p ω →
      InRect (frame (oldD ω)) (zv (oldD ω)) (C * Bv) (C * Av) (V ω) ∧
      InRect (frame (oldD ω)) (zx (oldD ω)) (C * Bx) (C * Ax) (X ω)) :
    ∃ (N : ℕ) (decode : Fin N → Clock × RootNormalLabel) (Y : Ω → Fin N),
      Function.Injective decode ∧ Function.Surjective Y ∧
      (∀ ω, decode (Y ω) = (clock ω, lineNormalLabel Bv Av Bx Ax
        (ov (clock ω)) (ox (clock ω)) (frame (oldD ω))
        (lineGridKey Av Ax (ov (clock ω)) (ox (clock ω)) (V ω) (X ω)))) ∧
      conditional (tableMeasure p) Y oldD ≤ 4 * Real.log (2 * ⌈C + 3⌉₊ + 1 : ℕ) ∧
      let q := Submission.Lib.BR3PacketAssembly.resampledTable p cell Y
      ∀ z : Ω × Fin N, 0 < q z →
        (decode z.2).1 = clock z.1 ∧
        InRect (decode z.2).2.1 (lineNormalVelocity Bv Av (decode z.2).2)
          (2 * Bv) (2 * Av) (V z.1) ∧
        InRect (decode z.2).2.1 (lineNormalPosition Bx Ax (decode z.2).2)
          (2 * Bx) (2 * Ax) (X z.1) := by
  classical
  let key (ω : Ω) := lineGridKey Av Ax (ov (clock ω)) (ox (clock ω)) (V ω) (X ω)
  let label (ω : Ω) : Clock × RootNormalLabel := (clock ω,
    lineNormalLabel Bv Av Bx Ax (ov (clock ω)) (ox (clock ω)) (frame (oldD ω)) (key ω))
  let labels : Finset (Clock × RootNormalLabel) := Finset.univ.image label
  let Label := {q // q ∈ labels}
  let enc : Fin (Fintype.card Label) ≃ Label := (Fintype.equivFin Label).symm
  let decode (j : Fin (Fintype.card Label)) : Clock × RootNormalLabel := (enc j).val
  let Y (ω : Ω) := enc.symm ⟨label ω, Finset.mem_image_of_mem label (Finset.mem_univ _)⟩
  have hinj : Function.Injective decode := by
    intro i j hh
    exact enc.injective (Subtype.ext hh)
  have hdecode (ω : Ω) : decode (Y ω) = label ω := by
    change (enc (enc.symm ⟨label ω, _⟩)).val = label ω
    rw [Equiv.apply_symm_apply]
  have hsurj : Function.Surjective Y := by
    intro j
    obtain ⟨ω, -, hω⟩ := Finset.mem_image.mp (enc j).property
    refine ⟨ω, hinj ?_⟩
    rw [hdecode]
    exact hω
  have hent := line_coarsening_conditional_entropy p hp hsum oldD Y V X clockD ov ox frame zv zx
    decode hinj hAv hAx hAvBv hAxBx hC (fun ω hω => by
      rw [hdecode]
      simp only [label, key, hclock ω hω]) hgeometry
  refine ⟨Fintype.card Label, decode, Y, hinj, hsurj, hdecode, hent, ?_⟩
  dsimp only
  intro z hz
  have hqeq (ω : Ω) (j : Fin (Fintype.card Label)) :
      Submission.Lib.BR3PacketAssembly.resampledTable p cell Y (ω, j) =
        Submission.Lib.BR3PacketCredit.resampledLaw p cell Y ω j := by
    unfold Submission.Lib.BR3PacketAssembly.resampledTable
    congr!
  rw [show z = (z.1, z.2) from rfl, hqeq] at hz
  have hspec := Submission.Lib.BR3PacketCredit.resampledLaw_spec p cell Y hp
  have hcurrent : 0 < p z.1 := by
    rw [← hspec.2.1 z.1]
    exact hz.trans_le (Finset.single_le_sum (fun j _ => hspec.1 z.1 j) (Finset.mem_univ z.2))
  obtain ⟨ω', hω', hcell', hY⟩ := hspec.2.2.2.2 z.1 z.2 hz
  obtain ⟨ht, hk⟩ := hcell z.1 ω' hcurrent hω' hcell'.symm
  have hlabel : decode z.2 = label ω' := by rw [← hY, hdecode]
  have hrect := line_cell_mem_normal_coarsening hAv hAx hAvBv hAxBx (frame (oldD ω'))
    (ov (clock z.1)) (ox (clock z.1)) (V z.1) (X z.1) (key ω') hk
  rw [hlabel]
  dsimp only [label]
  refine ⟨ht.symm, ?_, ?_⟩
  · simpa only [ht, lineNormalLabel] using hrect.1
  · simpa only [ht, lineNormalLabel] using hrect.2

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
