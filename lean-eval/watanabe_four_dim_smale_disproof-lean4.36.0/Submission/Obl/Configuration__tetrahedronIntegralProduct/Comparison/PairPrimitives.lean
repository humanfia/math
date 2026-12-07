-- Adapted from o003/x0014, 50a55eb, Submission/Obl/Disk__nontrivialFundamentalGroup/PairPrimitives.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CompactPrimitive
import Submission.Lib.PairFormRegion

/-!
# Relative compact primitives on the pair configuration chart

Use the first point and the chord as independent variables. On bounded
ranges of chord lengths, bounded support in the first point is equivalent
to bounded support in the pair. The coordinate changes commute with each
of the four face inclusions.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairPrimitives

open Set
open Submission.Lib
open Submission.Lib.TetrahedronIntegral (E square PairChart)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CompactPrimitive
open scoped ContDiff

noncomputable section

abbrev Chart := ℝ × ℝ × E × E
abbrev SideChart := ℝ × E × E

def endpoints (z : Chart) : PairChart := ((z.1,z.2.1),z.2.2.1,z.2.2.1+z.2.2.2)
def chord (z : PairChart) : Chart := (z.1.1,z.1.2,z.2.1,z.2.2-z.2.1)
def sideEndpoints (w : SideChart) : SideChart := (w.1,w.2.1,w.2.1+w.2.2)
def sideChord (w : SideChart) : SideChart := (w.1,w.2.1,w.2.2-w.2.1)

theorem smooth_endpoints : ContDiff ℝ ∞ endpoints := by unfold endpoints; fun_prop
theorem smooth_chord : ContDiff ℝ ∞ chord := by unfold chord; fun_prop
theorem smooth_sideEndpoints : ContDiff ℝ ∞ sideEndpoints := by unfold sideEndpoints; fun_prop
theorem smooth_sideChord : ContDiff ℝ ∞ sideChord := by unfold sideChord; fun_prop

def face (i : Fin 4) (w : SideChart) : Chart :=
  (![ (0,w.1), (1,w.1), (w.1,0), (w.1,1) ] i |>.1,
    ![ (0,w.1), (1,w.1), (w.1,0), (w.1,1) ] i |>.2, w.2)

theorem smooth_face (i : Fin 4) : ContDiff ℝ ∞ (face i) := by
  fin_cases i <;> unfold face <;> dsimp <;> fun_prop

theorem smooth_side (i : Fin 4) : ContDiff ℝ ∞ (PairFormRegion.side i) := by
  fin_cases i <;> unfold PairFormRegion.side <;> dsimp <;> fun_prop

theorem endpoints_face (i : Fin 4) : endpoints ∘ face i = PairFormRegion.side i ∘ sideEndpoints := by
  fin_cases i <;> rfl

theorem chord_face (i : Fin 4) : chord ∘ PairFormRegion.side i = face i ∘ sideChord := by
  fin_cases i <;> rfl

def chordSet (lengths : Set ℝ) : Set E := (fun v : E ↦ ‖v‖) ⁻¹' lengths

theorem pull_endpoints_zeroFaces {lengths : Set ℝ} {δ : PairFormRegion.Form 3}
    (hδ : PairFormRegion.ZeroSides lengths δ) :
    ZeroFaces (pull endpoints δ) (univ ×ˢ chordSet lengths) := by
  have h (i : Fin 4) (w : SideChart) (hw : w ∈ band (univ ×ˢ chordSet lengths)) :
      pull (face i) (pull endpoints δ) w = 0 := by
    rw [pull_comp δ ((smooth_face i).differentiable (by simp) w) (smooth_endpoints.differentiable (by simp) _),
      endpoints_face, ← pull_comp δ (smooth_sideEndpoints.differentiable (by simp) _)
        ((smooth_side i).differentiable (by simp) _)]
    apply pull_eq_zero (f := sideEndpoints)
    apply hδ i (sideEndpoints w) hw.1
    change ‖w.2.1 + w.2.2 - w.2.1‖ ∈ lengths
    rw [add_sub_cancel_left]
    exact hw.2.2
  constructor
  · intro c hc w hw
    rcases hc with rfl | rfl
    · exact h 0 w hw
    · exact h 1 w hw
  · intro c hc w hw
    rcases hc with rfl | rfl
    · exact h 2 w hw
    · exact h 3 w hw

theorem zeroSides_pull_chord {k : ℕ} {lengths : Set ℝ} {B : Form Chart k}
    (hB : ZeroFaces B (univ ×ˢ chordSet lengths)) : PairFormRegion.ZeroSides lengths (pull chord B) := by
  intro i w ht hw
  have hz : sideChord w ∈ band (univ ×ˢ chordSet lengths) := ⟨ht,trivial,hw⟩
  have h : pull (face i) B (sideChord w) = 0 := by
    fin_cases i
    · exact hB.first 0 (Or.inl rfl) hz
    · exact hB.first 1 (Or.inr rfl) hz
    · exact hB.second 0 (Or.inl rfl) hz
    · exact hB.second 1 (Or.inr rfl) hz
  change pull (PairFormRegion.side i) (pull chord B) w = 0
  rw [pull_comp B ((smooth_side i).differentiable (by simp) w) (smooth_chord.differentiable (by simp) _),
    chord_face, ← pull_comp B (smooth_sideChord.differentiable (by simp) w) ((smooth_face i).differentiable (by simp) _)]
  exact pull_eq_zero h

/-- Every closed, spatially bounded three-form with zero side traces on
an open bounded range of separations has a bounded primitive relative to
all four sides. -/
theorem exists_relative_pair_primitive {lengths : Set ℝ} {U : ℝ}
    (hop : IsOpen lengths) (hub : ∀ r ∈ lengths, r ≤ U) (δ : PairFormRegion.Form 3)
    (hs : PairFormRegion.On lengths (fun z ↦ ContDiffAt ℝ ∞ δ z ∧ extDeriv δ z = 0))
    (hb : PairFormRegion.Bounded lengths δ) (hf : PairFormRegion.ZeroSides lengths δ) :
    ∃ B : PairFormRegion.Form 2, PairFormRegion.IsRelativePrimitive lengths δ B := by
  obtain ⟨r,hr⟩ := hb
  let R := max r 0
  obtain ⟨m₀,hm₀⟩ := NormedSpace.exists_lt_norm ℝ E R
  let A := (univ : Set E) ×ˢ chordSet lengths
  have hat (z : Chart) (hz : z ∈ band (band A)) :
      (endpoints z).1 ∈ square ∧ ‖(endpoints z).2.2 - (endpoints z).2.1‖ ∈ lengths := by
    refine ⟨⟨hz.1,hz.2.1⟩,?_⟩
    change ‖z.2.2.1 + z.2.2.2 - z.2.2.1‖ ∈ lengths
    rw [add_sub_cancel_left]
    exact hz.2.2.2
  have hreg : Regular (pull endpoints δ) (band (band A)) :=
    fun z hz ↦ smooth_pull smooth_endpoints.contDiffAt (hs _ (hat z hz).1 (hat z hz).2).1
  have hclosed : Closed (pull endpoints δ) (band (band A)) := by
    intro z hz
    obtain ⟨hs',hd⟩ := hs _ (hat z hz).1 (hat z hz).2
    rw [extDeriv_pull smooth_endpoints.contDiffAt hs']
    exact pull_eq_zero hd
  have hsupport : EqOn (pull endpoints δ) 0 (band (band (outside E R ×ˢ chordSet lengths))) := by
    intro z hz
    have hz' : z ∈ band (band A) := ⟨hz.1,hz.2.1,trivial,hz.2.2.2⟩
    apply pull_eq_zero
    apply hr _ (hat z hz').1 (hat z hz').2
    exact lt_of_le_of_lt (le_max_left r 0)
      (lt_of_lt_of_le hz.2.2.1 (le_max_left _ _))
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨B,hB,hdB,hfB,hsB⟩ := exists_relative_primitive hrank ((hop.preimage continuous_norm).uniqueDiffOn)
    (le_max_right r 0) (m₀ := m₀) hm₀ hreg hclosed (pull_endpoints_zeroFaces hf) hsupport
  refine ⟨pull chord B, ?_, ?_, zeroSides_pull_chord hfB⟩
  · intro z hq hl
    have hz : chord z ∈ band (band A) := ⟨hq.1,hq.2,trivial,hl⟩
    refine ⟨smooth_pull smooth_chord.contDiffAt (hB _ hz), ?_⟩
    rw [extDeriv_pull smooth_chord.contDiffAt (hB _ hz)]
    calc
      pull chord (extDeriv B) z = pull chord (pull endpoints δ) z :=
        congrArg (fun v ↦ ContinuousAlternatingMap.compContinuousLinearMap v (fderiv ℝ chord z)) (hdB hz)
      _ = pull (endpoints ∘ chord) δ z := pull_comp δ (smooth_chord.differentiable (by simp) _)
        (smooth_endpoints.differentiable (by simp) _)
      _ = δ z := by
        have h : endpoints ∘ chord = id := by funext w; simp [endpoints,chord,add_comm w.2.1]
        rw [h]
        unfold pull
        rw [fderiv_id]
        rfl
  · refine ⟨R + max U 0, ?_⟩
    intro z hq hl hlarge
    apply pull_eq_zero
    apply hsB
    refine ⟨hq.1,hq.2,?_,hl⟩
    change R < ‖z.2.1‖
    have hnorm : ‖z.2.2‖ ≤ ‖z.2.2 - z.2.1‖ + ‖z.2.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z.2.2 - z.2.1) z.2.1
    have hu := hub _ hl
    have hU := le_max_left U 0
    have hp := le_max_right U 0
    rcases lt_max_iff.mp hlarge with h | h <;> linarith

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairPrimitives
