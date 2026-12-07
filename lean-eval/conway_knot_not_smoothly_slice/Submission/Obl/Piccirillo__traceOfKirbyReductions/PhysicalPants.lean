import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundDiagram
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Thickening

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Function Set LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Lib.MarkedHandles (redCircle)
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants (base cuffPlane cuffPlane_mem collarPoint_zero chart_of_sheet)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (regularAt_of_leftInverse RegularAt)
open scoped Topology ContDiff

noncomputable section

/-- Thicken a physical smooth sheet after transferring the red normalization to
its own floor coordinates. The same final diffeomorphism identifies all four labels. -/
theorem chart_of_carried_sheet {S : Fin 4 → Set R3} {D : Set R3} (F : Plane → R3)
    (sm : ContDiff ℝ ∞ F) (inj : InjOn F base) (der : ∀ p ∈ base, Injective (fderiv ℝ F p))
    (clear : Disjoint (F '' base) D)
    (carry : CarriesIn univ S (Fin.cons D (fun i => F '' (cuffPlane i '' circle1))))
    (red : CarriesIn univ (fun _ : Unit => S 0) (fun _ => redCircle)) :
    ∃ P : Chart, CarriesIn univ S ![redCircle,range (P.knot 0).curve,range (P.knot 1).curve,range (P.knot 2).curve] := by
  have norm : CarriesIn univ (fun _ : Unit => D) (fun _ => redCircle) :=
    (carry_reindex carry.symm (fun _ : Unit => (0 : Fin 4))).trans red
  obtain ⟨e,K,se,si,kc,sub,fix,im⟩ := norm
  have redImage : e '' D = redCircle := im ()
  have reg (x : R3) : RegularAt e x := regularAt_of_leftInverse (g := e.symm) se.contDiffAt
    (si.differentiable (by simp) _) (Filter.Eventually.of_forall e.symm_apply_apply)
  have gap : Disjoint ((e ∘ F) '' base) redCircle := by
    rw [image_comp,← redImage]
    exact disjoint_image_of_injective e.injective clear
  obtain ⟨P,onSheet⟩ := chart_of_sheet (e ∘ F) (se.comp sm) (e.injective.comp_injOn inj)
    (fun p hp => ((reg _).comp (show RegularAt F p from ⟨sm.contDiffAt,der p hp⟩)).inj) gap
  have cuff (i : Fin 3) : e '' (F '' (cuffPlane i '' circle1)) = range (P.knot i).curve := by
    rw [← P.cuff i,image_image,image_image]
    apply image_congr
    intro u hu
    rw [collarPoint_zero]
    exact (onSheet (cuffPlane_mem i hu)).symm
  refine ⟨P,carry.trans ⟨e,K,se,si,kc,sub,fix,fun i => ?_⟩⟩
  fin_cases i
  · exact redImage
  · exact cuff 0
  · exact cuff 1
  · exact cuff 2

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
