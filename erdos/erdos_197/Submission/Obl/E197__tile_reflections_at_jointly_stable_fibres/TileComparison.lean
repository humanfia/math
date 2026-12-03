import Submission.Lib.LayerTileRanks
import Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres.TileGeometry

namespace Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres

open Set MeasureTheory Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.LayerTileRanks
noncomputable section

private abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private theorem reflection_qmp :
    QuasiMeasurePreserving (fun z : ℝ × ℝ ↦ 2 * z.2 - z.1) plane volume :=
  QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y ↦
    (volume.measurePreserving_sub_left (2 * y)).quasiMeasurePreserving)

theorem measurable_presentColour (m : Model) (p : Phase) : Measurable (presentColour m p) := by
  apply measurable_to_bool
  have hw : Measurable (weight m.law m.haar false) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  simpa [presentColour, preimage, mem_singleton_iff] using
    (measurableSet_lt (hw.comp (measurable_id.prodMk (measurable_const (a := p)))) (measurable_const (a := (1/2 : ℝ))))

/-- Use the common supported real rank in the two source tiles. Each intersected
target tile is tested at almost every angular pair, and its neighbours have
different ranks. -/
theorem reflects_of_tile_ranks {m : Model} {u : ℝ →+ Phase} {p : Phase}
    {width : ℝ → ℝ} {cut : ℝ → AddCircle (1 : ℝ)} {rep : ℝ → (ℕ →₀ ℤ)}
    (hpos : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < width x)
    (hlabel : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ c, HasTileRanks m u p x (width x) (rep (width x)) (cut x) c)
    (hstable : ∀ c, ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ r, HasRank m c (x, p) r → r = a)
    (hties : TiesOnLine m u p) :
    ∀ᵐ z ∂plane, 0 < z.1 → 0 < z.2 → presentColour m p z.1 = presentColour m p z.2 →
      0 < 2 * z.2 - z.1 →
      let q := 2 * z.2 - z.1
      2 * width z.2 + width z.1 ≤ 3 * width q ∧
        (width z.1 = width z.2 → width z.2 = width q → cut q = cut z.2 + cut z.2 - cut z.1) := by
  choose ρ hρ using hstable
  have hlayers := (ae_restrict_iff' measurableSet_Ioi).mp
    (hpos.and (hlabel.and (ae_all_iff.mpr hρ)))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlayers,
    Measure.quasiMeasurePreserving_snd.ae hlayers, reflection_qmp.ae hlayers,
    ae_all_iff.mpr hties] with z hx hy hz ht xpos ypos hcolour zpos
  let c := presentColour m p z.1
  obtain ⟨hU, hX, hR⟩ := hx xpos
  obtain ⟨hV, hY, hS⟩ := hy ypos
  obtain ⟨hW, hZ, _⟩ := hz zpos
  obtain ⟨a, A, cutX, _, hA, hA₀⟩ := hX c
  obtain ⟨b, B, cutY, _, hB, hB₀⟩ := hY c
  obtain ⟨o, K, cutZ, hadj, hK, _⟩ := hZ c
  have hAeq := hR c _ (hA₀ rfl).2
  have hBeq := hS c _ (hB₀ hcolour).2
  have hpair (k : ℤ) : ∀ᵐ t ∂plane,
      t.1 ∈ Ioo a (a + width z.1) → t.2 ∈ Ioo b (b + width z.2) →
      2 * t.2 - t.1 ∈ tile o (width (2 * z.2 - z.1)) k → K k = ρ c := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hA 0),
      Measure.quasiMeasurePreserving_snd.ae (hB 0), reflection_qmp.ae (hK k),
      ht c xpos ypos zpos] with t first middle last tie htA htB htK
    have ha := first (by simpa only [Int.cast_zero, zero_mul, add_zero] using htA)
    have hb := middle (by simpa only [Int.cast_zero, zero_mul, add_zero] using htB)
    rw [hAeq] at ha
    rw [hBeq] at hb
    exact tie _ _ ha hb (last htK)
  have hgeom := widths_and_cuts_of_tile_reflection hU hV hW hadj hpair
  refine ⟨hgeom.1, fun hxy hyz ↦ ?_⟩
  rw [cutZ, cutY, cutX]
  simpa only [hxy, hyz] using hgeom.2 hxy hyz
    (characterValue (rep (width z.2)) p - if c then ((1/2 : ℝ) : AddCircle (1 : ℝ)) else 0)

end
end Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres
