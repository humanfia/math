-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/StarTips.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/StarTips.lean.
-- From this LOT tree, o011/x0019, StarTips.lean at e0207a2 (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.ProjectiveStar
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.StarRegularity
import Submission.Lib.RelativeGraphBraiding.Projection

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RelativeGraphBraiding
open Submission.Lib.RelativeGraphBraiding.GenericShadow (Regular)
noncomputable section

def inTip (i : Bool) : R3 :=
  projectiveTurn.H 1 (tilt.H 1 ((if i then (1/3:ℝ) else 1/5) • input i))

def outTip (i : Bool) : R3 :=
  projectiveTurn.H 1 (tilt.H 1 ((if i then (1/7:ℝ) else 1/11) • output i))

def tip : Fin 5 → R3 := ![center,inTip true,inTip false,outTip true,outTip false]

theorem shadow_tip (i : Fin 5) : horizontal (tip i) = vertex i.succ := by
  rw [vertex_values]
  have inc (j : Bool) :
      inTip j = projectiveTurn.H 1 (mkR3 (2+sign j*(if j then 1/3 else 1/5)) (-(if j then 1/3 else 1/5)) 0) := by
    unfold inTip; rw [tilt_input j (by cases j <;> norm_num)]
  have out (j : Bool) :
      outTip j = projectiveTurn.H 1 (mkR3 2 (if j then 1/7 else 1/11) (sign j*(if j then 1/7 else 1/11))) := by
    unfold outTip; rw [tilt_output j (by cases j <;> norm_num)]
  have proj (x y z : ℝ) (h : z ∈ Icc (-1) 1) :
      horizontal (projectiveTurn.H 1 (mkR3 x y z)) = ((1-z/4)⁻¹*x,(1-z/4)⁻¹*y) := by
    rw [projective_at_one _ h]; rfl
  fin_cases i
  · rfl
  · change horizontal (inTip true) = (7/3,-1/3)
    rw [inc,proj _ _ _ (by norm_num)]; norm_num [sign]
  · change horizontal (inTip false) = (9/5,-1/5)
    rw [inc,proj _ _ _ (by norm_num)]; norm_num [sign]
  · change horizontal (outTip true) = (56/27,4/27)
    rw [out,proj _ _ _ (by norm_num [sign])]; norm_num [sign]
  · change horizontal (outTip false) = (88/45,4/45)
    rw [out,proj _ _ _ (by norm_num [sign])]; norm_num [sign]

theorem shadow_injective : InjOn horizontal (range tip) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  rw [shadow_tip,shadow_tip] at h
  exact congrArg tip (Fin.succ_injective _ (vertex_injective h))

theorem shadow_off_axis : (0 : Submission.Lib.KnotTrace.Plane) ∉ horizontal '' range tip := by
  rintro ⟨_,⟨i,rfl⟩,h⟩
  rw [shadow_tip] at h
  have zero : vertex 0 = 0 := by rw [vertex_values]; rfl
  exact Fin.succ_ne_zero i (vertex_injective (h.trans zero.symm))

theorem shadow_regular : Regular (insert 0 (horizontal '' range tip)) := by
  have image : insert 0 (horizontal '' range tip) = range vertex := by
    ext p
    constructor
    · rintro (rfl|⟨_,⟨i,rfl⟩,rfl⟩)
      · exact ⟨0,by rw [vertex_values]; rfl⟩
      · exact ⟨i.succ,(shadow_tip i).symm⟩
    · rintro ⟨k,rfl⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · exact Or.inl (by rw [vertex_values]; rfl)
      · exact Or.inr ⟨tip i,mem_range_self i,shadow_tip i⟩
  exact image.symm ▸ regular_marks

def firstTag : Fin 4 → Fin 5 := ![1,2,0,0]
def lastTag : Fin 4 → Fin 5 := ![0,0,3,4]
def first (k : Fin 4) : R3 := tip (firstTag k)
def last (k : Fin 4) : R3 := tip (lastTag k)

theorem first_mem (k : Fin 4) : first k ∈ range tip := mem_range_self (firstTag k)
theorem last_mem (k : Fin 4) : last k ∈ range tip := mem_range_self (lastTag k)

theorem marked_end (x : R3) (h : x ∈ range tip) : ∃ k, first k = x ∨ last k = x := by
  obtain ⟨i,rfl⟩ := h
  have covers : ∀ j : Fin 5, ∃ k : Fin 4, firstTag k = j ∨ lastTag k = j := by decide
  obtain ⟨k,hk⟩ := covers i
  exact ⟨k,hk.imp (congrArg tip) (congrArg tip)⟩

theorem oriented_tip (k : Fin 4) :
    0 < (horizontal (first k)).1*(horizontal (last k)).2 -
      (horizontal (first k)).2*(horizontal (last k)).1 := by
  simp only [first,last,shadow_tip,vertex_values]
  fin_cases k <;> norm_num [firstTag,lastTag,Matrix.cons_val]

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
