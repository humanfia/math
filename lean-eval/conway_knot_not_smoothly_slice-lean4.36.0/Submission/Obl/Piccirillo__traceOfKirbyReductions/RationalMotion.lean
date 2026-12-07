import Submission.Obl.Piccirillo__traceOfKirbyReductions.TriangleMotion
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundedMoves
import Submission.Lib.KirbyMeridians.Meridian

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing Submission.Lib.KirbyBands Submission.Lib.KirbyIsotopy
open Submission.Lib.MarkedHandles (loopImage)
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval ContDiff

noncomputable section

/-- Finite sets of exceptional intersection points survive real realization of
a rational edge union and a convex hull. -/
theorem carrier_inter_hull {es : List Edge} {A : Set Point} (S : Finset Point)
    (hs : carrier es ∩ convexHull ℚ A ⊆ S) :
    realCarrier es ∩ convexHull ℝ (realPoint '' A) ⊆ realPoint '' (S : Set Point) := by
  rintro x ⟨⟨e,he,xe⟩,xa⟩
  by_contra h
  obtain ⟨y,ye,ya,away⟩ := rational_intersection xe xa
    (fun z hz eq => h ⟨z,hz,eq.symm⟩)
  exact away y (hs ⟨⟨e,he,ye⟩,ya⟩) rfl

/-- A rational triangle expansion gives a projected family on the whole curve,
remaining clear of the specified obstacle edges at every intermediate time. -/
theorem projected_expansion {p p' : Loop} {es : List Edge}
    (move : Expands p p' (carrier es)) {f : ℝ → R3}
    (reg : RegularParameter f) (germ : LinearGerms f) (im : range f = loopImage p)
    (clear : Disjoint (loopImage p) (realCarrier es)) :
    ∃ q : I → ℝ → R3, Continuous (uncurry q) ∧ LocallyProjected q ∧
      (∀ t, RegularParameter (q t)) ∧ q 0 = f ∧ range (q 1) = loopImage p' ∧
      ∀ t, Disjoint (range (q t)) (realCarrier es) := by
  classical
  obtain ⟨a,b,c,rest,ind,avoid,meet,hp,hq⟩ := move
  obtain ⟨K,H,hk,hb,hc⟩ := triangle_coordinates ind
  let triangle := convexHull ℝ ({realPoint a,realPoint b,realPoint c} : Set R3)
  let L := K + (1/2-K (realPoint c-realPoint a)) • H
  have LB : L (realPoint b-realPoint a) = 1 := by simp [L,hk,hb]
  have LC : L (realPoint c-realPoint a) = 1/2 := by simp [L,hc]
  let cell (i : Fin rest.length) := segment ℝ (realPoint rest[i].1) (realPoint rest[i].2)
  have cells : (⋃ i, cell i) = realCarrier rest := by
    ext x
    rw [mem_iUnion]; constructor
    · rintro ⟨i,xi⟩; exact ⟨_,List.getElem_mem i.isLt,xi⟩
    · rintro ⟨e,er,xh⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp er
      exact ⟨⟨j,hj⟩,xh⟩
  have closed (i) : IsClosed (cell i) := by
    dsimp [cell]; rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  have source : loopImage p = (⋃ i, cell i) ∪ segment ℝ (realPoint a) (realPoint b) := by
    rw [loopImage_closure,hp,image_union,closure_union,closure_cast_carrier,closure_cast_segment,cells]
  have dest : loopImage p' = ((⋃ i, cell i) ∪ segment ℝ (realPoint a) (realPoint c)) ∪
      segment ℝ (realPoint c) (realPoint b) := by
    rw [loopImage_closure,hq]
    simp only [image_union,closure_union,closure_cast_carrier,closure_cast_segment,cells]
  have contact : (⋃ i, cell i) ∩ triangle ⊆ {realPoint a,realPoint b} := by
    have e := carrier_inter_hull (es := rest) (A := {a,b,c}) ({a,b} : Finset Point)
      (by simpa using meet)
    simpa [triangle,cells] using e
  have avoid' : Disjoint triangle (realCarrier es) := by
    have e := carrier_inter_hull (es := es) (A := {a,b,c}) ∅
      (fun _ hx => (disjoint_left.mp avoid hx.2 hx.1).elim)
    apply disjoint_left.mpr
    intro x hx he
    have h := e ⟨he,by simpa [triangle] using hx⟩
    simp at h
  obtain ⟨q,ct,pr,rg,fst,last,within⟩ := triangle_motion cell closed (fun _ => convex_segment ..)
    reg germ _ _ _ L LB LC contact (im.trans source)
  refine ⟨q,ct,pr,rg,fst,last.trans dest.symm,fun t => ?_⟩
  apply Disjoint.mono_left (within t)
  exact disjoint_union_left.mpr ⟨clear.mono_left (source ▸ subset_union_left),avoid'⟩

theorem CarriesIn.symm {ι : Type*} {S T : ι → Set R3} {O : Set R3}
    (h : CarriesIn O S T) : CarriesIn O T S := by
  obtain ⟨e,K,se,si,ck,ko,fix,im⟩ := h
  refine ⟨e.symm,K,si,se,ck,ko,fun _ hx => e.symm_apply_eq.mpr (fix hx).symm,?_⟩
  intro i; rw [← im]; exact e.symm_image_image _

theorem CarriesIn.trans {ι : Type*} {S T U : ι → Set R3} {O : Set R3}
    (h : CarriesIn O S T) (h' : CarriesIn O T U) : CarriesIn O S U := by
  obtain ⟨e,K,se,ei,ck,ko,fix,im⟩ := h
  obtain ⟨d,M,sd,di,cm,mo,fix',im'⟩ := h'
  refine ⟨e.trans d,K ∪ M,sd.comp se,ei.comp di,ck.union cm,union_subset ko mo,?_,?_⟩
  · intro x hx
    change d (e x) = x
    rw [fix (fun hk => hx (Or.inl hk))]
    exact fix' (fun hm => hx (Or.inr hm))
  · intro i; change (d ∘ e) '' S i = U i; rw [image_comp,im,im']

/-- Simultaneous smooth identification for every sufficiently small common
choice of rounding kernel. Finite chains use the minimum of their radii. -/
def EquivalentRounds {ι : Type*} (O : Set R3) (f g : ι → ℝ → R3) : Prop :=
  ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r →
    CarriesIn O (fun i => range (mollify φ (f i))) (fun i => range (mollify φ (g i)))

theorem EquivalentRounds.symm {ι : Type*} {O : Set R3} {f g : ι → ℝ → R3}
    (h : EquivalentRounds O f g) : EquivalentRounds O g f := by
  obtain ⟨r,hr,act⟩ := h
  exact ⟨r,hr,fun φ le => (act φ le).symm⟩

theorem EquivalentRounds.trans {ι : Type*} {O : Set R3} {f g k : ι → ℝ → R3}
    (h : EquivalentRounds O f g) (h' : EquivalentRounds O g k) : EquivalentRounds O f k := by
  obtain ⟨r,hr,act⟩ := h
  obtain ⟨s,hs,act'⟩ := h'
  exact ⟨min r s,lt_min hr hs,fun φ le =>
    (act φ (le.trans (min_le_left ..))).trans (act' φ (le.trans (min_le_right ..)))⟩

theorem projected_const {A : Type*} [TopologicalSpace A] {f : ℝ → R3} (rf : RegularParameter f) :
    LocallyProjected (fun _ : A => f) := by
  intro t s
  obtain ⟨L,r,m,_,hr,hm,_,bound⟩ := rf.bounds s
  exact ⟨univ,univ_mem,r,hr,m,hm,L,fun _ _ u hu v hv le => (bound u hu v hv le).1⟩

/-- A projected motion of a single component can be performed in a labelled
link if its entire track misses the stationary components. Endpoint clocks may differ. -/
theorem round_one_motion {n : ℕ} (j : Fin n) (f g : Fin n → ℝ → R3)
    (rf : ∀ i, RegularParameter (f i)) (rg : ∀ i, RegularParameter (g i))
    (same : ∀ i ≠ j, range (f i) = range (g i))
    (apart : Pairwise fun i k => Disjoint (range (f i)) (range (f k)))
    (q : I → ℝ → R3) (cont : Continuous (uncurry q)) (proj : LocallyProjected q)
    (regular : ∀ t, RegularParameter (q t)) (fst : q 0 = f j) (last : range (q 1) = range (g j))
    (clear : ∀ t i, i ≠ j → Disjoint (range (q t)) (range (f i))) :
    EquivalentRounds univ f g := by
  let H (t : I) (i : Fin n) := if i = j then q t else f i
  have Hreg (t i) : RegularParameter (H t i) := by by_cases e : i = j <;> simp [H,e,regular,rf]
  have Hd (t) : Pairwise fun i k => Disjoint (range (H t i)) (range (H t k)) := by
    intro i k ne
    by_cases ei : i = j
    · rw [ei] at ne ⊢; simpa [H,ne.symm] using clear t k ne.symm
    by_cases ek : k = j
    · rw [ek]; simpa [H,ei] using (clear t i ei).symm
    simpa [H,ei,ek] using apart ne
  have Hc (i) : Continuous (fun z : I × ℝ => H z.1 i z.2) := by
    by_cases e : i = j
    · simpa [H,e,uncurry_def] using cont
    · simpa [H,e,comp_def] using (rf i).cont.comp (continuous_snd (X := I))
  have Hl (i) : LocallyProjected (fun t => H t i) := by
    by_cases e : i = j
    · simpa [H,e] using proj
    · simpa [H,e] using projected_const (A := I) (rf i)
  have first : H 0 = f := by funext i; by_cases e : i=j <;> simp_all [H]
  have end_im (i) : range (H 1 i) = range (g i) := by
    by_cases e : i=j
    · simpa [H,e] using last
    · simpa [H,e] using same i e
  obtain ⟨r,hr,move⟩ := move_mollified H Hc (fun t i => (Hreg t i).per) (fun t i => (Hreg t i).inj) Hl
    Hd isOpen_univ (fun _ _ => subset_univ _)
  have firstMove : EquivalentRounds univ f (H 1) := by
    refine ⟨r,hr,fun φ le => ?_⟩
    exact first ▸ CarriesIn.of_compact_move (move φ le 0 1)
  exact firstMove.trans (retime_link (H 1) g (Hreg 1) rg end_im (Hd 1) isOpen_univ (fun _ => subset_univ _))

/-- The standard polygon clock makes sense as a function for every vertex list. -/
def loopClock (p : Loop) (s : ℝ) : R3 := plCurve (p.map realPoint) (s/period*p.length)

theorem loop_clock_data {p : Loop} (simple : Simple p) :
    RegularParameter (loopClock p) ∧ LinearGerms (loopClock p) ∧ range (loopClock p) = loopImage p := by
  let P : PLKnot := ⟨p.map realPoint,by simpa using simple.1⟩
  have simpP := (Submission.Lib.KirbyRealization.simple_iff_rationalSimple (P := P) rfl).mpr simple
  have eq : loopClock p = Submission.Lib.KnotMotion.parameter P := by
    funext t; simp [loopClock,Submission.Lib.KnotMotion.parameter,P,period]
  rw [eq]
  exact ⟨regularParameter_of_simple _ simpP,polygon_linear_germs _,(range_polygon_parameter _).trans
    (Submission.Lib.MarkedHandles.loopImage_eq (P := P) rfl).symm⟩

private theorem expand_one_label {n : ℕ} (j : Fin n) (p q : Fin n → Loop)
    (sp : ∀ i, Simple (p i)) (sq : ∀ i, Simple (q i)) (same : ∀ i ≠ j, p i = q i)
    (apart : Pairwise fun i k => Disjoint (loopImage (p i)) (loopImage (p k)))
    {es : List Edge} (avoid : realCarrier es = ⋃ i : {i : Fin n // i ≠ j}, loopImage (p i))
    (move : Expands (p j) (q j) (carrier es)) :
    EquivalentRounds univ (loopClock ∘ p) (loopClock ∘ q) := by
  have fp := fun i => loop_clock_data (sp i)
  have fq := fun i => loop_clock_data (sq i)
  have ap : Disjoint (loopImage (p j)) (realCarrier es) := by
    rw [avoid,disjoint_iUnion_right]; exact fun i => apart i.property.symm
  obtain ⟨H,ct,pr,reg,fst,last,clr⟩ := projected_expansion move (fp j).1 (fp j).2.1 (fp j).2.2 ap
  exact round_one_motion j _ _ (fun i => (fp i).1) (fun i => (fq i).1)
    (fun i hi => congrArg (range ∘ loopClock) (same i hi))
    (fun i k ne => by simpa only [comp_apply,(fp _).2.2] using apart ne)
    H ct pr reg fst (last.trans (fq j).2.2.symm) (fun t i ne => (clr t).mono_right (by
      rw [comp_apply,(fp _).2.2,avoid]
      exact subset_iUnion_of_subset ⟨i,ne⟩ Subset.rfl))

/-- Every frozen rational isotopy step, including subdivisions and reversals,
identifies all small smooth roundings of the labelled link. -/
theorem isotopy_step_rounds {n : ℕ} (j : Fin n) (p q : Fin n → Loop)
    (sp : ∀ i, Simple (p i)) (sq : ∀ i, Simple (q i)) (same : ∀ i ≠ j, p i = q i)
    (disP : Pairwise fun i k => Disjoint (loopImage (p i)) (loopImage (p k)))
    (disQ : Pairwise fun i k => Disjoint (loopImage (q i)) (loopImage (q k)))
    {es : List Edge} (avoid : realCarrier es = ⋃ i : {i : Fin n // i ≠ j}, loopImage (p i))
    (move : IsotopyStep (p j) (q j) (carrier es)) :
    EquivalentRounds univ (loopClock ∘ p) (loopClock ∘ q) := by
  rcases move with eq | exp | exp
  · apply retime_link _ _ (fun i => (loop_clock_data (sp i)).1) (fun i => (loop_clock_data (sq i)).1)
    · intro i
      simp only [(loop_clock_data (sp _)).2.2,(loop_clock_data (sq _)).2.2]
      by_cases e : i=j
      · rw [e,loopImage_closure,loopImage_closure,eq]
      · rw [same i e]
    · intro i k ne; simpa only [comp_apply,(loop_clock_data (sp _)).2.2] using disP ne
    · exact isOpen_univ
    · exact fun _ => subset_univ _
  · exact expand_one_label j p q sp sq same disP avoid exp
  · apply EquivalentRounds.symm
    apply expand_one_label j q p sq sp (fun i ne => (same i ne).symm) disQ _ exp
    rw [avoid]
    exact iUnion_congr fun i => congrArg loopImage (same i i.property)

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
