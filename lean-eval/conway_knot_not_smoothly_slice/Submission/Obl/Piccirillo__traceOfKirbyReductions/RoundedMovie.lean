import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundDiagram
import Submission.Obl.Piccirillo__traceOfKirbyReductions.CuffComparison
import Submission.Obl.Piccirillo__traceOfKirbyReductions.FloorAtlas
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundedCancellationTrace
import Submission.Obl.Piccirillo__traceOfKirbyReductions.MovieFacts

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.ProjectedCurveSmoothing
open Submission.Lib.MarkedHandles (loopImage redCircle HandleAtlas handleAtlas_swap)
open Submission.Lib.KnotTrace (TraceSpace IsZeroTrace)
open Submission.Lib.PantsBlock (Chart pair)

noncomputable section

/-- The same smoothing kernel is used on the complete labelled diagram. -/
def RoundedPresents (φ : ContDiffBump (0 : ℝ)) (d : Diagram) (T : Set TraceSpace) : Prop :=
  ∃ J : Bool → Knot, CarriesIn univ (roundedDiagram φ d) (normalizedDiagram J) ∧ HandleAtlas J T

private theorem rounded_chosen {φ d J T} (h : CarriesIn univ (roundedDiagram φ d) (normalizedDiagram J)) :
    RoundedPresents φ d T ↔ HandleAtlas J T := by
  refine ⟨?_,fun atJ => ⟨J,h,atJ⟩⟩
  rintro ⟨K,other,atK⟩
  exact (handleAtlas_iff_of_carry (other.symm.trans h)).mp atK

private theorem rounded_carry {φ d e T} (h : CarriesIn univ (roundedDiagram φ d) (roundedDiagram φ e)) :
    RoundedPresents φ d T ↔ RoundedPresents φ e T := by
  constructor
  · rintro ⟨J,c,atJ⟩
    exact ⟨J,h.symm.trans c,atJ⟩
  · rintro ⟨J,c,atJ⟩
    exact ⟨J,h.trans c,atJ⟩

private theorem rounded_swap {φ r b g T} : RoundedPresents φ ⟨r,b,g⟩ T ↔ RoundedPresents φ ⟨r,g,b⟩ T := by
  suffices f : ∀ {b g}, RoundedPresents φ ⟨r,b,g⟩ T → RoundedPresents φ ⟨r,g,b⟩ T from ⟨f,f⟩
  rintro b g ⟨J,⟨e,K,se,si,kc,sub,fix,im⟩,atlas⟩
  refine ⟨fun i => J (!i),⟨e,K,se,si,kc,sub,fix,fun i => ?_⟩,handleAtlas_swap atlas⟩
  fin_cases i
  · exact im 0
  · exact im 2
  · exact im 1

private theorem rounded_slide (charts : RoundedSlideCharts) {r b g b' : Loop}
    (hd : Diagram.Valid ⟨r,b,g⟩) (he : Diagram.Valid ⟨r,b',g⟩) (h : Slide r b g b') :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∀ T,
      RoundedPresents φ ⟨r,b,g⟩ T ↔ RoundedPresents φ ⟨r,b',g⟩ T := by
  obtain ⟨a,ha,geom⟩ := charts hd he h
  obtain ⟨bnd,hb,slide⟩ := atlas_iff_of_rounded_slide h hd.2.1 hd.2.2.1 he.2.1
  refine ⟨min a bnd,lt_min ha hb,?_⟩
  intro φ le T
  by_cases red : normalizedRed φ r
  · obtain ⟨P,carry⟩ := geom φ (le.trans (min_le_left ..)) red
    have atP := slide φ (le.trans (min_le_right ..)) P carry T
    obtain ⟨e,K,se,si,kc,sub,fix,im⟩ := carry
    have old : CarriesIn univ (roundedDiagram φ ⟨r,b,g⟩) (normalizedDiagram (pair P.knot 0)) := by
      refine ⟨e,K,se,si,kc,sub,fix,fun i => ?_⟩
      fin_cases i
      · exact im 0
      · exact im 1
      · exact im 2
    have newK : CarriesIn univ (roundedDiagram φ ⟨r,b',g⟩) (normalizedDiagram (pair P.knot 2)) := by
      refine ⟨e,K,se,si,kc,sub,fix,fun i => ?_⟩
      fin_cases i
      · exact im 0
      · exact im 3
      · exact im 2
    exact (rounded_chosen old).trans (atP.trans (rounded_chosen newK).symm)
  · have no {v : Loop} (p : RoundedPresents φ ⟨r,v,g⟩ T) : False := by
      obtain ⟨J,carry,_⟩ := p
      exact red (red_of_triple (d := ⟨r,v,g⟩) (φ := φ) (J := J) carry)
    exact ⟨fun p => (no p).elim,fun p => (no p).elim⟩

private theorem rounded_move (charts : RoundedSlideCharts) {d e : Diagram} (hd : d.Valid) (he : e.Valid)
    (move : Move d e) : ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∀ T,
      RoundedPresents φ d T ↔ RoundedPresents φ e T := by
  suffices ordinary : ∀ (i a b : Fin 3), (∀ k, k ≠ i ↔ k = a ∨ k = b) →
      (∀ k ≠ i, diagramLoops d k = diagramLoops e k) →
      IsotopyStep (diagramLoops d i) (diagramLoops e i) (locus (diagramLoops d a) ∪ locus (diagramLoops d b)) →
      ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∀ T,
        RoundedPresents φ d T ↔ RoundedPresents φ e T by
    cases move with
    | red step => exact ordinary 0 1 2 (by decide) (by intro k h; fin_cases k <;> first | rfl | exact (h rfl).elim) step
    | blue step => exact ordinary 1 0 2 (by decide) (by intro k h; fin_cases k <;> first | rfl | exact (h rfl).elim) step
    | green step => exact ordinary 2 0 1 (by decide) (by intro k h; fin_cases k <;> first | rfl | exact (h rfl).elim) step
    | slideBlue h => exact rounded_slide charts hd he h
    | slideGreen h =>
      obtain ⟨ε,hε,act⟩ := rounded_slide charts (valid_swap hd) (valid_swap he) h
      exact ⟨ε,hε,fun φ le T => rounded_swap.trans ((act φ le T).trans rounded_swap.symm)⟩
  intro i a b other same step
  obtain ⟨ε,hε,carry⟩ := rounded_diagram_step hd he i a b other same step
  exact ⟨ε,hε,fun φ le _ => rounded_carry (carry φ le)⟩

private theorem rounded_movie (charts : RoundedSlideCharts) {d e : Diagram} (hd : d.Valid)
    (movie : Relation.ReflTransGen (fun a b : Diagram => Move a b ∧ b.Valid) d e) :
    e.Valid ∧ ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∀ T,
      RoundedPresents φ d T ↔ RoundedPresents φ e T := by
  induction movie with
  | refl => exact ⟨hd,1,zero_lt_one,fun _ _ _ => Iff.rfl⟩
  | tail _ step ih =>
    obtain ⟨hv,a,ha,first⟩ := ih
    obtain ⟨b,hb,last⟩ := rounded_move charts hv step.2 step.1
    exact ⟨step.2,min a b,lt_min ha hb,fun φ le T =>
      (first φ (le.trans (min_le_left ..)) T).trans (last φ (le.trans (min_le_right ..)) T)⟩

private theorem rounded_terminal {r b g : Loop} (hd : Diagram.Valid ⟨r,b,g⟩) (hc : Cancels r b g) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∃ K : Knot,
      Set.UnorientedTopAmbIsotopic (range K.curve) (loopImage g) ∧
      ∀ T, RoundedPresents φ ⟨r,b,g⟩ T ↔ IsZeroTrace K T := by
  obtain ⟨ε,hε,cancel⟩ := rounded_cancellation_trace hd hc
  refine ⟨ε,hε,?_⟩
  intro φ small
  obtain ⟨J,carry,rep,trace⟩ := cancel φ small
  exact ⟨J true,rep,fun T => (rounded_chosen (d := ⟨r,b,g⟩) (φ := φ) (J := J) (T := T) carry).trans (trace T)⟩

private theorem rounded_reduction (charts : RoundedSlideCharts) {d : Diagram} {P : PLKnot} (h : Reduces d P) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∃ K : Knot, P.HasSmoothRepresentative K ∧
      ∀ T, RoundedPresents φ d T ↔ IsZeroTrace K T := by
  obtain ⟨hd,last,survivor,finalKnot,movie,cancel,tail,vertices⟩ := h
  obtain ⟨hv,a,ha,frames⟩ := rounded_movie charts hd movie
  have terminal : ∃ b > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ b → ∃ K : Knot,
      Set.UnorientedTopAmbIsotopic (range K.curve) (loopImage survivor) ∧
      ∀ T, RoundedPresents φ last T ↔ IsZeroTrace K T := by
    obtain ⟨r,b,g⟩ := last
    rcases cancel with ⟨hc,rfl⟩ | ⟨hc,rfl⟩
    · exact rounded_terminal hv hc
    · obtain ⟨ε,hε,endpt⟩ := rounded_terminal (valid_swap hv) hc
      refine ⟨ε,hε,?_⟩
      intro φ small
      obtain ⟨K,rep,trace⟩ := endpt φ small
      exact ⟨K,rep,fun T => rounded_swap.trans (trace T)⟩
  obtain ⟨b,hb,endpt⟩ := terminal
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro φ small
  obtain ⟨K,rep,eqv⟩ := endpt φ (small.trans (min_le_right ..))
  refine ⟨K,?_,fun T => (frames φ (small.trans (min_le_left ..)) T).trans (eqv T)⟩
  change Set.UnorientedTopAmbIsotopic (range K.curve) P.image
  rw [← Submission.Lib.MarkedHandles.loopImage_eq vertices]
  exact isotopy_along_tail rep tail

/-- Two finite reducing movies admit a common initial smoothing radius.
The witness from the first endpoint transports its exact trace across both movies. -/
theorem trace_from_rounded_slides (charts : RoundedSlideCharts) (d : Diagram) (P Q : PLKnot) (T : Set TraceSpace)
    (first : Reduces d P) (second : Reduces d Q) (input : ∀ C : Knot, P.HasSmoothRepresentative C → IsZeroTrace C T) :
    ∃ K : Knot, Q.HasSmoothRepresentative K ∧ IsZeroTrace K T := by
  obtain ⟨a,ha,hP⟩ := rounded_reduction charts first
  obtain ⟨b,hb,hQ⟩ := rounded_reduction charts second
  let r := min a b
  have pos : 0 < r := lt_min ha hb
  let φ : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos pos,half_lt_self pos⟩
  obtain ⟨C,repC,atlasC⟩ := hP φ (min_le_left ..)
  obtain ⟨K,repK,atlasK⟩ := hQ φ (min_le_right ..)
  exact ⟨K,repK,(atlasK T).mp ((atlasC T).mpr (input C repC))⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
