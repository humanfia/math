import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RectanglePerimeter
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.ArcClock

open Set Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section

abbrev lift := DiskSweep.planeAtZero

def readPlane : R3 →ᵃ[ℝ] LinkPlane := (LinearMap.fst ℝ LinkPlane ℝ).toAffineMap.comp
  Pyramid.pack.symm.toAffineEquiv.toAffineMap

@[simp] theorem read_lift (z : LinkPlane) : readPlane (lift z) = z := by
  change (Pyramid.pack.symm (Pyramid.pack (z,0))).1 = z
  rw [Pyramid.pack.symm_apply_apply]

theorem lift_inj : Injective lift := (show LeftInverse readPlane lift from read_lift).injective

private abbrev Arc (p q : LinkPlane) (U : Set LinkPlane) := PolyArc (lift p) (lift q) (lift '' U)

private theorem arc_seg {p q : LinkPlane} (neq : p ≠ q) : Arc p q (segment ℝ p q) := by
  rw [Arc,image_segment]
  exact PolyArc.edge (lift_inj.ne neq)

private theorem arc_join {p q r : LinkPlane} {S T : Set LinkPlane} (a : Arc p q S) (b : Arc q r T)
    (single : ∀ z ∈ S, z ∈ T → z = q) : Arc p r (S ∪ T) := by
  rw [Arc,image_union]
  apply a.join b
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
  exact congrArg lift (single z hz (lift_inj eq ▸ hw))

private def vertical (x l r : ℝ) : Set LinkPlane := {z | z 0 = x ∧ z 1 ∈ Icc l r}
private def horizontal (y l r : ℝ) : Set LinkPlane := {z | z 1 = y ∧ z 0 ∈ Icc l r}

private theorem varc (x : ℝ) {l r : ℝ} (lr : l < r) : Arc (xy x l) (xy x r) (vertical x l r) := by
  have eq : segment ℝ (xy x l) (xy x r) = vertical x l r := Set.ext (vertical_segment lr.le _)
  exact eq ▸ arc_seg (fun e => lr.ne (congrArg (· 1) e))

private theorem harc (y : ℝ) {l r : ℝ} (lr : l < r) : Arc (xy l y) (xy r y) (horizontal y l r) := by
  have eq : segment ℝ (xy l y) (xy r y) = horizontal y l r := Set.ext (horizontal_segment lr.le _)
  exact eq ▸ arc_seg (fun e => lr.ne (congrArg (· 0) e))

def central (b : ℝ) := vertical 0 (-b) b

/-- The other route from height -b to b along the rectangle. -/
def exterior (b : ℝ) : Set LinkPlane :=
  (((vertical 0 (-5) (-b) ∪ horizontal (-5) 0 4) ∪ vertical 4 (-5) 3) ∪ horizontal 3 0 4) ∪ vertical 0 b 3

theorem mem_central {z : LinkPlane} {b : ℝ} : z ∈ central b ↔ z 0 = 0 ∧ z 1 ∈ Icc (-b) b := Iff.rfl

theorem exterior_arc {b : ℝ} (pos : 0 < b) (hi : b < 3) :
    PolyArc (lift (xy 0 (-b))) (lift (xy 0 b)) (lift '' exterior b) := by
  have v₀ := (varc 0 (show -5 < -b by linarith)).symm
  have h₁ := harc (-5) (show (0:ℝ)<4 by norm_num)
  have v₂ := varc 4 (show (-5:ℝ)<3 by norm_num)
  have h₃ := (harc 3 (show (0:ℝ)<4 by norm_num)).symm
  have v₄ := (varc 0 hi).symm
  apply arc_join (arc_join (arc_join (arc_join v₀ h₁ ?_) v₂ ?_) h₃ ?_) v₄
  all_goals
    intro z hz hk
    simp only [mem_union,vertical,horizontal,mem_ofPred_eq,mem_Icc] at hz hk
    apply xy_ext <;> simp only [xy_fst,xy_snd] <;> grind

theorem cover {b : ℝ} (pos : 0 < b) (hi : b < 3) : central b ∪ exterior b = perimeter.carrier := by
  ext z
  rw [mem_perimeter]
  simp only [central,exterior,vertical,horizontal,mem_ofPred_eq,mem_union,mem_Icc]
  grind

theorem crossing {b : ℝ} (_pos : 0 < b) (hi : b < 3) {z : LinkPlane}
    (h : z ∈ central b) (k : z ∈ exterior b) : z = xy 0 (-b) ∨ z = xy 0 b := by
  simp only [central,exterior,vertical,horizontal,mem_ofPred_eq,mem_union,mem_Icc] at h k
  have e : z 1 = -b ∨ z 1 = b := by grind
  exact e.imp (xy_ext h.1) (xy_ext h.1)

/-- The exterior source arc has its own finite-affine, oriented, injective
unit-interval parametrization. -/
theorem exterior_clock {b : ℝ} (pos : 0 < b) (hi : b < 3) :
    ∃ f : ℝ → LinkPlane, Continuous f ∧ Formulas f ∧ InjOn f (Icc 0 1) ∧
      f '' Icc 0 1 = exterior b ∧ f 0 = xy 0 (-b) ∧ f 1 = xy 0 b := by
  obtain ⟨f,cf,pf,inj,im,lo,up⟩ := Crosscut.arc_clock (exterior_arc pos hi)
  have maps : MapsTo f (Icc 0 1) (lift '' exterior b) := image_subset_iff.mp im.subset
  have left {x : R3} (hx : x ∈ lift '' exterior b) : lift (readPlane x) = x := by
    obtain ⟨z,_,rfl⟩ := hx
    rw [read_lift]
  refine ⟨readPlane ∘ f,readPlane.continuous_of_finiteDimensional.comp cf,(Formulas.affine _).comp pf,
    fun t ht s hs eq => inj ht hs ((left (maps ht)).symm.trans ((congrArg lift eq).trans (left (maps hs)))),?_,?_,?_⟩
  · rw [image_comp,im,image_image]; simp
  · change readPlane (f 0) = _; rw [lo,read_lift]
  · change readPlane (f 1) = _; rw [up,read_lift]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
