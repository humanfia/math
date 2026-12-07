import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.PositionGeometry
import Submission.Lib.BR3PacketCut.TwoColumnIntersection
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketCut

/-- The actual fine strip label has only the depth-error entropy after
its physical query and aperture are known. All geometry and index counts
are derived from the native sites and the predicted normal field. -/
theorem fine_strip_entropy_given_query_aperture
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {h η Cp : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η) (hCp : 0 ≤ Cp) (ht : S.t = 2 * h)
    (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (normals : (Fin 4 → ℤ) → ℂ) (hnormals : ∀ q, ‖normals q‖ = 1)
    (origin : Query → Fin 2 → ℝ)
    (N : FiniteMenu (query S width j off))
    (M : FiniteMenu (fineStripKey S width j off
      (fun q => complexRealFrame (normals q) (hnormals q)) origin))
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
    (hshape : ∀ ω, 0 < p.probability ω → (S.HP - S.t) / 2 - η ≤ (D (p.label ω)).a)
    (halign : ∀ ω, 0 < p.probability ω →
      |(apertureFrame (D (p.label ω)) / normals (query S width j off (p.site ω)).1).im| ≤
        Cp * S.ε ^ (4 * h)) :
    conditional (tableMeasure p.probability) (fun ω => M.index (p.site ω))
      (fun ω => (N.index (p.site ω), p.label ω)) ≤
        2 * (η * S.ℓ + Real.log (9 + 4 * Cp)) := by
  letI : IsProbabilityMeasure (tableMeasure p.probability) :=
    tableMeasure_probability p.probability p.nonneg p.total
  obtain ⟨ω₀, _, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => p.nonneg ω)).mp
    (show (0 : ℝ) < ∑ ω, p.probability ω by rw [p.total]; norm_num)
  letI : Nonempty (Fin M.count) := ⟨M.index (p.site ω₀)⟩
  let frames := fun q => complexRealFrame (normals q) (hnormals q)
  let index : Fin M.count → Fin 2 → ℤ := fun z => ![(M.decode z).2.1, (M.decode z).2.2]
  let known : Fin M.count → Query := fun z => (M.decode z).1
  let recover : Fin N.count × Fin k → Query := fun x => N.decode x.1
  let coordinate : Ω → Fin 2 → ℝ := fun ω =>
    let q := query S width j off (p.site ω)
    let v := frames q.1 (S.refPos (p.site ω))
    ![(v 0 + origin q 0) / S.ρ0, (v 1 + origin q 1) / S.σt]
  have hinj : Function.Injective (fun z => (known z, index z)) := by
    intro z z' he
    apply M.decode_injective
    apply Prod.ext
    · exact congrArg (fun v : Query × (Fin 2 → ℤ) => v.1) he
    · have hidx := congrArg Prod.snd he
      exact Prod.ext (by simpa [index] using congrFun hidx 0)
        (by simpa [index] using congrFun hidx 1)
  have hknown (ω : Ω) (_ : 0 < p.probability ω) :
      known (M.index (p.site ω)) = recover (N.index (p.site ω), p.label ω) := by
    simp only [known, recover, M.decode_index, N.decode_index, fineStripKey]
  have hindex (ω : Ω) (i : Fin 2) : index (M.index (p.site ω)) i =
      ⌊coordinate ω i / S.ε ^ (0 : ℝ)⌋ := by
    rw [Real.rpow_zero, div_one]
    simp only [index, M.decode_index, fineStripKey]
    fin_cases i <;> simp [coordinate, frames]
  have hdiam (ω ω' : Ω) (hω : 0 < p.probability ω) (hω' : 0 < p.probability ω')
      (he : (N.index (p.site ω), p.label ω) = (N.index (p.site ω'), p.label ω')) :
      ∀ i, |coordinate ω i - coordinate ω' i| ≤
        (2 + 2 * Cp) * S.ε ^ ((0 : ℝ) - η) := by
    have hq : query S width j off (p.site ω) = query S width j off (p.site ω') := by
      have hh := congrArg N.decode (congrArg Prod.fst he)
      simpa only [N.decode_index] using hh
    have hd : p.label ω = p.label ω' := congrArg Prod.snd he
    let q := query S width j off (p.site ω)
    let U := frames q.1
    have hgeometry := fine_strip_projection_diameter hS hh hη hCp ht width j off hq
      (p.support ω hω).2.1 (by rw [hd]; exact (p.support ω' hω').2.1)
      (hshape ω hω) (normals q.1) (hnormals q.1) (halign ω hω)
    simp only [map_sub, PiLp.sub_apply] at hgeometry
    have hcoord (i : Fin 2) : coordinate ω i - coordinate ω' i =
        (U (S.refPos (p.site ω) - S.refPos (p.site ω'))) i /
          (if i = 0 then S.ρ0 else S.σt) := by
      fin_cases i <;>
        simp [coordinate, frames, U, q, ← hq, map_sub, PiLp.sub_apply] <;> ring
    have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
    have hσ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS
    have hone : 1 ≤ S.ε ^ (-η) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
    have hconstant : 2 ≤ (2 + 2 * Cp) * S.ε ^ (-η) := by
      have hc : 0 ≤ 2 + 2 * Cp := by positivity
      have hh := mul_le_mul_of_nonneg_left hone hc
      nlinarith
    intro i
    rw [hcoord, abs_div, zero_sub]
    fin_cases i
    · simp [abs_of_pos hρ]
      apply (div_le_iff₀ hρ).mpr
      exact hgeometry.1.trans (mul_le_mul_of_nonneg_right hconstant hρ.le)
    · simp [abs_of_pos hσ]
      apply (div_le_iff₀ hσ).mpr
      nlinarith [hgeometry.2]
  have hh := conditional_grid_entropy_of_fiber_diameter (tableMeasure p.probability)
    (fun ω => M.index (p.site ω)) (fun ω => (N.index (p.site ω), p.label ω))
    index known recover hinj (fun ω => 0 < p.probability ω)
    (Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p.probability p.nonneg)
    hknown coordinate hS.1 hS.2.1.le hη (show 0 ≤ 2 + 2 * Cp by positivity) hindex hdiam
  simpa only [Fintype.card_fin, Nat.cast_ofNat,
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ℓ,
    show 2 * (2 + 2 * Cp) + 5 = 9 + 4 * Cp by ring] using hh

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
