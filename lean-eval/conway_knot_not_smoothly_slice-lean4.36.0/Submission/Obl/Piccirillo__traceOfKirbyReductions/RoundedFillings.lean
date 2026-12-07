import Submission.Obl.Piccirillo__traceOfKirbyReductions.LinkConvolution
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RationalMotion
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.PantsBlock Submission.Lib.KirbyBands Submission.Lib.KirbyPants
open Submission.Lib.MarkedHandles (loopImage)
open Submission.Lib.ProjectedCurveSmoothing

noncomputable section

/-- Transport the filling of a difference map using the second endpoint as
origin in each fiber. This works for arbitrary boundary parametrizations. -/
theorem zero_linking_image (e : R3 ≃ₜ R3) {A B : Set R3} (h : ZeroLinking A B) :
    ZeroLinking (e '' A) (e '' B) := by
  intro a b ha hb am bm
  have pull {S : Set R3} {f : Submission.Lib.KnotTrace.Plane → R3} (hm : MapsTo f circle1 (e '' S)) :
      MapsTo (e.symm ∘ f) circle1 S := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := hm hx
    simpa only [comp_apply,← eq,e.symm_apply_apply] using hy
  let a' := e.symm ∘ a
  let b' := e.symm ∘ b
  obtain ⟨G,hc,nz,rim⟩ := h a' b' (e.symm.continuous.comp_continuousOn ha)
    (e.symm.continuous.comp_continuousOn hb) (pull am) (pull bm)
  have bc : ContinuousOn (fun p : Submission.Lib.KnotTrace.Plane × Submission.Lib.KnotTrace.Plane => b' p.2)
      (disk2 ×ˢ circle1) :=
    (e.symm.continuous.comp_continuousOn hb).comp continuous_snd.continuousOn (fun _ hx => hx.2)
  refine ⟨fun z => e (G z + b' z.2) - e (b' z.2),
    (e.continuous.comp_continuousOn (hc.add bc)).sub (e.continuous.comp_continuousOn bc),?_,?_⟩
  · intro z hz hn
    exact nz z hz (add_right_cancel ((e.injective (sub_eq_zero.mp hn)).trans (zero_add _).symm))
  · intro u hu v hv
    simp only [rim u hu v hv,sub_add_cancel,a',b',comp_apply,e.apply_symm_apply]

private theorem zero_linking_disjoint {A B : Set R3} (h : ZeroLinking A B) : Disjoint A B := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨G,_,nz,rim⟩ := h (fun _ => x) (fun _ => x) continuousOn_const continuousOn_const
    (fun _ _ => hx) (fun _ _ => hy)
  have hu : ((1,0) : Submission.Lib.KnotTrace.Plane) ∈ circle1 := by norm_num [circle1]
  apply nz ((1,0),(1,0)) ⟨le_of_eq hu,hu⟩
  simpa only [sub_self] using rim _ hu _ hu

private theorem zero_linking_of_chain {p q : Loop} (hp : Simple p)
    (chain : BoundsInComplement (p.map realPoint) (loopImage q)) : ZeroLinking (loopImage p) (loopImage q) := by
  let P : PLKnot := ⟨p.map realPoint,by simpa using hp.1⟩
  rw [Submission.Lib.MarkedHandles.loopImage_eq (P := P) rfl]
  exact Submission.Piccirillo.differenceFillingsOfPolygonBoundary P _
    ((Submission.Lib.KirbyRealization.simple_iff_rationalSimple (P := P) rfl).mpr hp) chain

/-- The old cuff and the outer cuff of a rational slide are disjoint. The
specified chain for their ordered linking gives a nonvanishing difference. -/
theorem old_outer_disjoint {r b g b' : Loop} (slide : Slide r b g b') (hb : Simple b) :
    Disjoint (loopImage b) (loopImage b') :=
  zero_linking_disjoint (zero_linking_of_chain hb (realData_of_slide slide).2.2.1)

/-- The three ordered linking certificates of a slide survive the actual
joint rounding of its polygonal cuffs. -/
theorem rounded_slide_fillings {r b g b' : Loop} (h : Slide r b g b')
    (hb : Simple b) (hg : Simple g) (hb' : Simple b') :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∀ i j : Fin 3, i < j →
      ZeroLinking (range (mollify φ (loopClock (![b,g,b'] i)))) (range (mollify φ (loopClock (![b,g,b'] j)))) := by
  let p : Fin 3 → Loop := ![b,g,b']
  have simple (i) : Simple (p i) := by fin_cases i <;> first | exact hb | exact hg | exact hb'
  obtain ⟨_,bg,bb',gb'⟩ := realData_of_slide h
  have z (i j : Fin 3) (lt : i < j) : ZeroLinking (loopImage (p i)) (loopImage (p j)) := by
    fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((by decide : ¬_ ) lt)
    | exact zero_linking_of_chain hb bg
    | exact zero_linking_of_chain hb bb'
    | exact zero_linking_of_chain hg gb'
  let f (i : Fin 3) := loopClock (p i)
  have images (i) : range (f i) = loopImage (p i) := (loop_clock_data (simple i)).2.2
  have apart : Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
    intro i j neq
    rw [images,images]
    rcases lt_or_gt_of_ne neq with lt | gt
    · exact zero_linking_disjoint (z i j lt)
    · exact (zero_linking_disjoint (z j i gt)).symm
  obtain ⟨ε,pos,move⟩ := link_isotopy_to_convolution f (fun i => (loop_clock_data (simple i)).1) apart
  refine ⟨ε,pos,?_⟩
  intro φ small i j lt
  obtain ⟨Φ,act⟩ := move φ small
  let e : R3 ≃ₜ R3 := ⟨⟨Φ.H 1,Φ.Hinv 1,Φ.inv_left 1,Φ.inv_right 1⟩,
    Φ.continuous.comp (.prodMk_right 1),Φ.continuous_inv.comp (.prodMk_right 1)⟩
  have eq (k) : e '' loopImage (p k) = range (mollify φ (f k)) := by
    rw [← images,← range_comp]
    exact congrArg range (funext (act k))
  change ZeroLinking (range (mollify φ (f i))) (range (mollify φ (f j)))
  rw [← eq,← eq]
  exact zero_linking_image e (z i j lt)

/-- Read ordered fillings on the smooth cuff images after a common ambient
change of coordinates. -/
theorem carried_zero_linking {n : ℕ} {S T : Fin n → Set R3} {O : Set R3}
    (carry : CarriesIn O S T) (initial : ∀ i j, i < j → ZeroLinking (S i) (S j)) :
    ∀ i j, i < j → ZeroLinking (T i) (T j) := by
  obtain ⟨e,_,_,_,_,_,_,act⟩ := carry
  intro i j lt
  rw [← act,← act]
  exact zero_linking_image e (initial i j lt)

/-- The four-label smooth marking of a slide supplies the three ordered
surface-parallel fillings of its thickened pants chart. -/
theorem slide_chart_fillings {r b g b' : Loop} (slide : Slide r b g b')
    (hb : Simple b) (hg : Simple g) (hb' : Simple b') :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∀ P : Chart,
      CarriesIn univ (fun i : Fin 4 => range (mollify φ (loopClock (![r,b,g,b'] i))))
        ![Submission.Lib.MarkedHandles.redCircle,range (P.knot 0).curve,range (P.knot 1).curve,range (P.knot 2).curve] →
      ∀ i j, i < j → ZeroLinking (range (P.knot i).curve) (range (P.knot j).curve) := by
  obtain ⟨ε,hε,fill⟩ := rounded_slide_fillings slide hb hg hb'
  refine ⟨ε,hε,?_⟩
  intro φ small P carry
  apply carried_zero_linking (S := fun i : Fin 3 => range (mollify φ (loopClock (![b,g,b'] i))))
    (O := univ) _ (fill φ small)
  obtain ⟨e,K,se,si,ck,sub,fix,act⟩ := carry
  refine ⟨e,K,se,si,ck,sub,fix,fun i => ?_⟩
  fin_cases i
  · exact act 1
  · exact act 2
  · exact act 3

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
