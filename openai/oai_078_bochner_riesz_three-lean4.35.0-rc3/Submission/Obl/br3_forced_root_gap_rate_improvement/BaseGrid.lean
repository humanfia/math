import Submission.Obl.br3_forced_root_gap_rate_improvement.BaseGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open Submission.Lib.BR3PacketCut
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

noncomputable def baseGridKey {S : PacketSystem} {T : Type*} {cT : T → ℝ}
    {VT YT : T → E2} {C r u : ℝ} {j : Fin 16}
    (M : BufferedMenu S cT VT YT C r u j) (b : ℝ) (P : Fin M.count) : ℝ × (Fin 4 → ℤ) :=
  (M.time P, fun i => ⌊twoColumnCoordinates
    (gridVelocityMidpoint S.ε u j (M.bins P))
    (gridPositionMidpoint S.ε u j (M.bins P)) i / S.ε ^ b⌋)

namespace ExtendedLaw

/-- The coarser grid is reconstructed from every compatible physical
aperture by a fixed list, on any current sample law. -/
theorem base_grid_entropy_given_aperture
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2} {C r u b : ℝ}
    (hC : 1 ≤ C) (hrt : r ≤ S.t) (hbu : b ≤ u)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    (N : FiniteMenu (baseGridKey M b))
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ExtendedLaw S D Ω) (hshape : ∀ ω, 0 < p.probability ω → b ≤ (D (p.label ω)).b) :
    conditional (tableMeasure p.probability) (fun ω => N.index (M.output (p.site ω))) p.label ≤
      4 * Real.log 11 := by
  letI := tableMeasure_probability p.probability p.nonneg p.total
  have hpositive := Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive
    p.probability p.nonneg
  haveI : Nonempty (Fin N.count) := by
    obtain ⟨ω, hω⟩ := hpositive.exists
    exact ⟨N.index (M.output (p.site ω))⟩
  have hknown (ω : Ω) (hω : 0 < p.probability ω) :
      (N.decode (N.index (M.output (p.site ω)))).1 = apertureEarlierTime S r (D (p.label ω)) := by
    rw [N.decode_index]
    exact M.time_of_compatible hS.1 hS.2.1 hrt (p.support ω hω).2.1
  have hgeometry : ∀ᵐ ω ∂tableMeasure p.probability, ∀ i : Fin 4,
      |twoColumnCoordinates (gridVelocityMidpoint S.ε u j (M.bins (M.output (p.site ω))))
          (gridPositionMidpoint S.ε u j (M.bins (M.output (p.site ω)))) i -
        twoColumnCoordinates (apertureVelocityCenter C (D (p.label ω)))
          (aperturePositionCenter S C r (D (p.label ω))) i| ≤ 3 * S.ε ^ (b - 0) := by
    filter_upwards [hpositive] with ω hω
    have h := buffered_midpoint_column_distances hS hC hrt hbu M
      (p.support ω hω).2.1 (p.support ω hω).1 (hshape ω hω)
    intro i
    fin_cases i
    · simpa [twoColumnCoordinates, Complex.sub_re] using (Complex.abs_re_le_norm _).trans h.1
    · simpa [twoColumnCoordinates, Complex.sub_im] using (Complex.abs_im_le_norm _).trans h.1
    · simpa [twoColumnCoordinates, Complex.sub_re] using (Complex.abs_re_le_norm _).trans h.2
    · simpa [twoColumnCoordinates, Complex.sub_im] using (Complex.abs_im_le_norm _).trans h.2
  have hresult := Information.conditional_grid_entropy_of_known_label
    (tableMeasure p.probability) (fun ω => N.index (M.output (p.site ω))) p.label
    (fun q => (N.decode q).2) (fun q => (N.decode q).1)
    (fun label => apertureEarlierTime S r (D label)) N.decode_injective
    (hpositive.mono hknown)
    (fun ω => twoColumnCoordinates (gridVelocityMidpoint S.ε u j (M.bins (M.output (p.site ω))))
      (gridPositionMidpoint S.ε u j (M.bins (M.output (p.site ω)))))
    (fun label => twoColumnCoordinates (apertureVelocityCenter C (D label))
      (aperturePositionCenter S C r (D label)))
    hS.1 hS.2.1.le (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 3)
    (fun ω i => congrFun (congrArg Prod.snd (N.decode_index (M.output (p.site ω)))) i)
    hgeometry
  simpa only [Fintype.card_fin, Nat.cast_ofNat, zero_mul, zero_add,
    show (2 : ℝ) * 3 + 5 = 11 by norm_num] using hresult

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
