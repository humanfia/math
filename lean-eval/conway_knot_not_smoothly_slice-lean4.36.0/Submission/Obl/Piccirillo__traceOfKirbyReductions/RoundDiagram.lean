import Submission.Obl.Piccirillo__traceOfKirbyReductions.RationalMotion
import Submission.Lib.PantsBlock

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyIsotopy Submission.Lib.ProjectedCurveSmoothing
open Submission.Lib.KirbyMeridians (disjoint_loopImage)
open Submission.Lib.MarkedHandles (redCircle loopImage)
open Submission.Lib.PantsBlock (Chart)

noncomputable section

def diagramLoops (d : Diagram) : Fin 3 → Loop := ![d.red,d.blue,d.green]

def roundedDiagram (φ : ContDiffBump (0 : ℝ)) (d : Diagram) (i : Fin 3) : Set R3 :=
  range (mollify φ (loopClock (diagramLoops d i)))

def normalizedDiagram (J : Bool → Knot) : Fin 3 → Set R3 :=
  ![redCircle,range (J false).curve,range (J true).curve]

def normalizedRed (φ : ContDiffBump (0 : ℝ)) (r : Loop) : Prop :=
  CarriesIn univ (fun _ : Unit => range (mollify φ (loopClock r))) (fun _ => redCircle)

/-- A four-component chart comparison for a single rational slide. -/
def RoundedSlideCharts : Prop :=
  ∀ {r b g b' : Loop}, Diagram.Valid ⟨r,b,g⟩ → Diagram.Valid ⟨r,b',g⟩ → Slide r b g b' →
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → normalizedRed φ r → ∃ P : Chart,
      CarriesIn univ (fun i : Fin 4 => range (mollify φ (loopClock (![r,b,g,b'] i))))
        ![redCircle,range (P.knot 0).curve,range (P.knot 1).curve,range (P.knot 2).curve]

theorem carry_reindex {ι κ : Type*} {S T : ι → Set R3} {O : Set R3}
    (h : CarriesIn O S T) (k : κ → ι) : CarriesIn O (S ∘ k) (T ∘ k) := by
  obtain ⟨e,K,se,si,hK,sub,fix,im⟩ := h
  exact ⟨e,K,se,si,hK,sub,fix,fun j => im (k j)⟩

theorem red_of_triple {φ : ContDiffBump (0 : ℝ)} {d : Diagram} {J : Bool → Knot}
    (h : CarriesIn univ (roundedDiagram φ d) (normalizedDiagram J)) : normalizedRed φ d.red :=
  carry_reindex h (fun _ : Unit => (0 : Fin 3))

private theorem diagram_simple {d : Diagram} (h : d.Valid) (i : Fin 3) : Simple (diagramLoops d i) := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

private theorem diagram_disjoint {d : Diagram} (h : d.Valid) :
    Pairwise fun i j => Disjoint (loopImage (diagramLoops d i)) (loopImage (diagramLoops d j)) := by
  obtain ⟨_,_,_,rb,rg,bg⟩ := h
  intro i j ne
  apply disjoint_loopImage
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact rb | exact rb.symm | exact rg | exact rg.symm | exact bg | exact bg.symm

private theorem remaining_edges (p : Fin 3 → Loop) (i a b : Fin 3)
    (other : ∀ k, k ≠ i ↔ k = a ∨ k = b) :
    realCarrier (edges (p a) ++ edges (p b)) = ⋃ k : {k : Fin 3 // k ≠ i}, loopImage (p k) := by
  have both : realCarrier (edges (p a) ++ edges (p b)) = loopImage (p a) ∪ loopImage (p b) := by
    ext x
    simp [loopImage_carrier,realCarrier,or_and_right,exists_or]
  rw [both]
  ext x
  constructor
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨⟨a,(other a).mpr (Or.inl rfl)⟩,hx⟩
    · exact mem_iUnion.mpr ⟨⟨b,(other b).mpr (Or.inr rfl)⟩,hx⟩
  · intro hx
    obtain ⟨⟨k,hk⟩,hx⟩ := mem_iUnion.mp hx
    rcases (other k).mp hk with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx

/-- Uniform smooth identification for a single ordinary move, with the
other two colors as the exact union of the rational obstacle edges. -/
theorem rounded_diagram_step {d e : Diagram} (hd : d.Valid) (he : e.Valid) (i a b : Fin 3)
    (other : ∀ k, k ≠ i ↔ k = a ∨ k = b)
    (same : ∀ k ≠ i, diagramLoops d k = diagramLoops e k)
    (step : IsotopyStep (diagramLoops d i) (diagramLoops e i)
      (locus (diagramLoops d a) ∪ locus (diagramLoops d b))) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε →
      CarriesIn univ (roundedDiagram φ d) (roundedDiagram φ e) := by
  apply isotopy_step_rounds i (diagramLoops d) (diagramLoops e) (diagram_simple hd) (diagram_simple he)
    same (diagram_disjoint hd) (diagram_disjoint he) (remaining_edges _ i a b other)
  convert step using 2
  ext x
  simp [locus,carrier,or_and_right,exists_or]

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
