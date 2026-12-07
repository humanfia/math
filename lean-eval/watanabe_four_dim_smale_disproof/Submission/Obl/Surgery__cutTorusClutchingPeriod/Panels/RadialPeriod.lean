import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MiddlePeriod
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelExterior
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.TorusIntegrability

/- Adapted from this LOT tree, o003, x0014 at 4080155, RadialPeriod.lean. -/

/-! # Period of a cut torus with both caps attached -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RadialPeriod

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Set MeasureTheory
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

noncomputable section

variable {T : CutTorus}

def coordinates (T : CutTorus) : SquareCoordinates :=
  ⟨PanelExterior.position T,PanelExterior.smooth_position T,fun _ hq _ hx ↦ PanelExterior.position_fixed T hq hx⟩

def squareForm (H : CutCap.Filling T) : SquarePairForm where
  coordinates := coordinates T
  form := CutPanels.form H
  smooth z hq hr hu := (PanelRegularity.regular H z ⟨hq,hr,norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)⟩).1
  symmetric := PanelExterior.symmetric H
  exterior := ⟨_,PanelExterior.one_lt_bound T,fun _ hq hd he ↦ PanelExterior.exterior H hq hd he⟩

theorem integrable (H : CutCap.Filling T) : IntegrableOn (density (CutPanels.form H)) configurations :=
  SquarePairForm.integrableOn_configurations (squareForm H)

/-- Capping with the same prescribed pair form on the two sides of the seam
preserves the full six-edge integral. -/
theorem period_eq (H : CutCap.Filling T) :
    (∫ z in configurations, density (CutPanels.form H) z) = period T :=
  MiddlePeriod.period_eq_of_cap_integrable H
    ((integrable H).mono_set inter_subset_left) ((integrable H).mono_set inter_subset_left)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RadialPeriod
