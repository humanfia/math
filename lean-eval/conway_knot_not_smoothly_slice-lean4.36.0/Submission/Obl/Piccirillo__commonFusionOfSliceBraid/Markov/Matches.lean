import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.FinitePLCalculus
import Submission.Lib.OrientedPolygonMoves

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open LeanEval.KnotTheory Lib.OrientedPolygonMoves Lib.PolygonalMoves
open Piccirillo__rectangularLinkOfGridReading (finitePL_symm finitePL_trans)
noncomputable section

/-- The finite PL map matches all the named oriented polygonal clocks. -/
def Matches {ι : Type*} (P Q : ι → PLKnot) : Prop :=
  ∃ h : R3 ≃ₜ R3, FinitePL h ∧ ∀ i t, h (loop (P i) t) = loop (Q i) t

theorem Matches.symm {ι : Type*} {P Q : ι → PLKnot} (h : Matches P Q) : Matches Q P := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f.symm,finitePL_symm hf,fun i s => (f.symm_apply_eq).mpr (e i s).symm⟩

theorem Matches.trans {ι : Type*} {P Q R : ι → PLKnot} (h : Matches P Q) (k : Matches Q R) : Matches P R := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := k
  exact ⟨f.trans g,finitePL_trans hf hg,fun i s => (congrArg g (e i s)).trans (d i s)⟩

theorem Matches.refl {ι : Type*} (P : ι → PLKnot) : Matches P P :=
  ⟨Homeomorph.refl _,⟨∅,by simp,fun _ _ => rfl⟩,fun _ _ => rfl⟩

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
