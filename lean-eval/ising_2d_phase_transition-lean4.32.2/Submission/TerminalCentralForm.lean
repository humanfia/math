import Submission.ExteriorCenter
import Submission.TerminalLocalForm

open scoped BigOperators

namespace Submission.TerminalCentralForm

open ExteriorAlgebra
open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorCenter Submission.ExteriorPfaffian
open Submission.Helpers Submission.TerminalExpansion
open Submission.TerminalLocalForm Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

noncomputable def centralSiteLocalForm (p : IsingSite L) :
    CentralExterior (Terminal L) :=
  centralEdgeWedge (p, 0) (p, 1) +
    centralEdgeWedge (p, 0) (p, 2) +
    centralEdgeWedge (p, 0) (p, 3) +
    centralEdgeWedge (p, 1) (p, 2) +
    centralEdgeWedge (p, 1) (p, 3) +
    centralEdgeWedge (p, 2) (p, 3)

noncomputable def centralSiteTopWedge (p : IsingSite L) :
    CentralExterior (Terminal L) :=
  centralEdgeWedge (p, 0) (p, 1) *
    centralEdgeWedge (p, 2) (p, 3)

noncomputable def centralTerminalLocalForm :
    CentralExterior (Terminal L) :=
  ∑ p : IsingSite L, centralSiteLocalForm p

noncomputable def centralTerminalExternalForm (i : Fin 4) (t : ℝ) :
    CentralExterior (Terminal L) :=
  ∑ e : IsingBond L,
    (t * terminalBondSign i e) •
      centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)

noncomputable def centralTerminalForm (i : Fin 4) (t : ℝ) :
    CentralExterior (Terminal L) :=
  centralTerminalLocalForm + centralTerminalExternalForm i t

@[simp]
theorem coe_centralSiteLocalForm (p : IsingSite L) :
    (centralSiteLocalForm p :
      ExteriorAlgebra ℝ (Coordinate (Terminal L))) = siteLocalForm p := by
  rfl

@[simp]
theorem coe_centralSiteTopWedge (p : IsingSite L) :
    (centralSiteTopWedge p :
      ExteriorAlgebra ℝ (Coordinate (Terminal L))) = siteTopWedge p := by
  rfl

@[simp]
theorem coe_centralTerminalLocalForm :
    (centralTerminalLocalForm (L := L) :
      ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      skewTwoForm (terminalLocalMatrix L) := by
  rw [skewTwoForm_terminalLocalMatrix]
  simp [centralTerminalLocalForm]

@[simp]
theorem coe_centralTerminalExternalForm (i : Fin 4) (t : ℝ) :
    (centralTerminalExternalForm (L := L) i t :
      ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      skewTwoForm (terminalExternalMatrix L i t) := by
  rw [skewTwoForm_terminalExternalMatrix]
  simp [centralTerminalExternalForm]

@[simp]
theorem coe_centralTerminalForm (i : Fin 4) (t : ℝ) :
    (centralTerminalForm (L := L) i t :
      ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      skewTwoForm (terminalMatrix L i t) := by
  rw [centralTerminalForm, terminalMatrix_eq_local_add_external,
    skewTwoForm_add]
  change
    (centralTerminalLocalForm (L := L) :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) +
      (centralTerminalExternalForm (L := L) i t :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      skewTwoForm (terminalLocalMatrix L) +
        skewTwoForm (terminalExternalMatrix L i t)
  rw [coe_centralTerminalLocalForm, coe_centralTerminalExternalForm]

theorem centralSiteLocalForm_sq (p : IsingSite L) :
    centralSiteLocalForm p ^ 2 = (2 : ℝ) • centralSiteTopWedge p := by
  apply Subtype.ext
  exact siteLocalForm_sq p

theorem centralSiteLocalForm_cube (p : IsingSite L) :
    centralSiteLocalForm p ^ 3 = 0 := by
  apply Subtype.ext
  exact siteLocalForm_cube p

end Submission.TerminalCentralForm
