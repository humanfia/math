import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyPictures
import Submission.Lib.SpliceCollar
import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Sew
import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Stationary

/-! Sew the collar to the reversed stationary strip along the shared arc. -/

open Submission.Obl.Piccirillo__sewCollarToLongitudeStrip

theorem Submission.Piccirillo.sewCollarToLongitudeStrip : ∀ (r k p q s : Submission.Lib.KirbyBands.Loop) (D : Submission.Lib.SpliceCollar.Site r k p q) (C : Submission.Lib.SpliceCollar.Collar p s), Submission.Lib.KirbyBands.Simple k → Submission.Lib.KirbyBands.Simple p → Submission.Lib.SpliceCollar.Site.Fits D (Submission.Lib.SpliceCollar.Collar.map C) → Submission.Lib.KirbyPictures.PantsMap r s k q := by
  intro r k p q s D C _ _ hfit
  have leftPanel := panel_of_cylinder D.simpleOld D.oldRim (collar_pl C) C.injective C.base
  rw [C.upper] at leftPanel
  obtain ⟨L⟩ := leftPanel
  obtain ⟨R⟩ := stationary_panel D
  apply sew_panels L R hfit.2 (hfit.1.mono_right Set.subset_union_left) D.clearRed
  rw [Set.union_comm, ← locus_circuit,D.newRim]
