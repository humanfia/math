-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/GlueDiskArcs.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.BoundaryArcs
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces
open DiskSquare

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions

/-- Two compact parametrizations with the same fibers give identical quotient spaces. -/
theorem common_quotient {D X Y : Type} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (p : D → X) (q : D → Y) (cp : Continuous p) (cq : Continuous q) (sp : Surjective p)
    (sq : Surjective q) (same : ∀ a b, p a = p b ↔ q a = q b) :
    ∃ e : X ≃ₜ Y, ∀ a, e (p a) = q a := by
  obtain ⟨s,hs⟩ := sp.hasRightInverse
  let f := q ∘ s
  have eff (a : D) : f (p a) = q a := (same _ _).mp (hs _)
  have cf : Continuous f := (cp.isClosedMap.isQuotientMap cp sp).continuous_iff.mpr
    (by rwa [show f ∘ p = q from funext eff])
  have inj : Injective f := by
    intro x y h
    exact (hs x).symm.trans (((same (s x) (s y)).mpr h).trans (hs y))
  have sur : Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := sq y
    exact ⟨p a,eff a⟩
  have : CompactSpace X := isCompact_univ_iff.mp (sp.range_eq ▸ isCompact_range cp)
  exact ⟨cf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,sur⟩),eff⟩

/-- Match two pairs of compact embedded pieces by comparing only their cross-identifications. -/
theorem homeomorph_of_two_pieces {D X Y : Type} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f g : C(D,X)) (p q : C(D,Y)) (jf : Injective f) (jg : Injective g)
    (jp : Injective p) (jq : Injective q)
    (cover : ∀ x, x ∈ range f ∪ range g) (cover' : ∀ y, y ∈ range p ∪ range q)
    (cross : ∀ a b, f a = g b ↔ p a = q b) : Nonempty (X ≃ₜ Y) := by
  let F := Sum.elim f g
  let G := Sum.elim p q
  have sF : Surjective F := by
    intro x
    obtain ⟨z,rfl⟩ | ⟨z,rfl⟩ := cover x
    · exact ⟨.inl z,rfl⟩
    · exact ⟨.inr z,rfl⟩
  have sG : Surjective G := by
    intro y
    obtain ⟨z,rfl⟩ | ⟨z,rfl⟩ := cover' y
    · exact ⟨.inl z,rfl⟩
    · exact ⟨.inr z,rfl⟩
  obtain ⟨e,_⟩ := common_quotient F G (f.continuous.sumElim g.continuous)
    (p.continuous.sumElim q.continuous) sF sG (by
      rintro (a|a) (b|b)
      · exact jf.eq_iff.trans jp.eq_iff.symm
      · exact cross _ _
      · exact eq_comm.trans ((cross _ _).trans eq_comm)
      · exact jg.eq_iff.trans jq.eq_iff.symm)
  exact ⟨e⟩

noncomputable def polygonDisk : PolygonCell 0 ≃ₜ ModelDisk where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := PolygonCell.continuous_val.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

noncomputable def squareDisk : square ≃ₜ ModelDisk :=
  (squareCellHomeomorph 0).trans polygonDisk

private def sidePoint (t : unitInterval) : boundary :=
  ⟨⟨1,2*(t:ℝ)-1⟩,by
    change max |(1:ℝ)| |2*(t:ℝ)-1| = 1
    rw [abs_one,max_eq_left]
    exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩

private abbrev sideSquare (t : unitInterval) : square := boundaryInclusion (sidePoint t)

private theorem continuous_side : Continuous sidePoint := by
  apply Continuous.subtype_mk
  change Continuous (fun t : unitInterval => Complex.mk 1 (2*(t:ℝ)-1))
  have h : Continuous (fun t : unitInterval => (1 : ℂ) + ((2*(t:ℝ)-1:ℝ):ℂ)*Complex.I) := by fun_prop
  convert h using 1
  funext t
  apply Complex.ext <;> simp

private theorem injective_side : Injective sidePoint := by
  intro x y h
  have he := congrArg (fun z : boundary => z.val.im) h
  change 2*(x:ℝ)-1 = 2*(y:ℝ)-1 at he
  exact Subtype.ext (by linarith)

private theorem cross_side (x y : square) :
    leftPlacement x = rightPlacement y ↔ ∃ t, x = sideSquare t ∧ y = sideSquare t := by
  constructor
  · intro h
    have hre := congrArg (fun z : square => z.val.re) h
    have him := congrArg (fun z : square => z.val.im) h
    rw [leftPlacement_re,rightPlacement_re] at hre
    rw [leftPlacement_im,rightPlacement_im] at him
    have ex : x.val.re = 1 := by linarith [square_re_le_one x,square_re_le_one y]
    have ey : y.val.re = 1 := by linarith
    have im := abs_le.mp ((abs_im_le_maxAbs _).trans x.property)
    let t : unitInterval := ⟨(x.val.im+1)/2,by constructor <;> linarith [im.1,im.2]⟩
    refine ⟨t, Subtype.ext (Complex.ext ex ?_), Subtype.ext (Complex.ext ey ?_)⟩ <;>
      change _ = 2*((x.val.im+1)/2)-1 <;> linarith
  · rintro ⟨t,rfl,rfl⟩
    exact leftPlacement_eq_rightPlacement_of_re_eq_one _ _ rfl rfl rfl

variable {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {A B S : Set X}

private theorem straight_side [PlaneFacts] (a : ModelDisk ≃ₜ A) (c : unitInterval ≃ₜ S) (sub : S ⊆ frontier A) :
    ∃ L : square ≃ₜ A, ∀ t, (L (sideSquare t)).val = (c t).val := by
  obtain ⟨b,hb⟩ := parametrized_frontier a
  let u := b.symm ∘ inclusion sub ∘ c
  have cu : Continuous u := b.symm.continuous.comp ((continuous_inclusion sub).comp c.continuous)
  have ju : Injective u := b.symm.injective.comp ((inclusion_injective sub).comp c.injective)
  obtain ⟨R,hR⟩ := match_circle_arcs (boundaryCircleHomeomorph.continuous.comp continuous_side)
    (boundaryCircleHomeomorph.injective.comp injective_side) cu ju
  refine ⟨(squareCellHomeomorph 0).trans ((PolygonCell.radialHomeomorph R).trans (polygonDisk.trans a)),?_⟩
  intro t
  simp only [Homeomorph.trans_apply,sideSquare,squareCellHomeomorph_boundary,
    PolygonCell.radialHomeomorph_ofCircle]
  change (a (rim (R (boundaryCircleHomeomorph (sidePoint t))))).val = _
  rw [← hb,show R (boundaryCircleHomeomorph (sidePoint t)) = u t from hR t]
  exact congrArg Subtype.val (b.apply_symm_apply _)

set_option maxHeartbeats 650000 in
/-- The union of two embedded disks in a Hausdorff surface is a disk when
their entire intersection is one embedded closed interval. -/
theorem union_along_arc [PlaneFacts] (da : IsDiskRegion A) (db : IsDiskRegion B)
    (arc : Nonempty (unitInterval ≃ₜ ↑(A ∩ B))) : IsDiskRegion (A ∪ B) := by
  obtain ⟨a⟩ := da
  obtain ⟨b⟩ := db
  obtain ⟨c⟩ := arc
  have empty := empty_interior_of_arc c
  obtain ⟨L,hL⟩ := straight_side a c (inter_subset_frontier b empty)
  have sub : A ∩ B ⊆ frontier B := by
    rw [inter_comm] at empty ⊢
    exact inter_subset_frontier a empty
  obtain ⟨R,hR⟩ := straight_side b c sub
  let p : C(square,↑(A ∪ B)) := ⟨inclusion subset_union_left ∘ L,(continuous_inclusion _).comp L.continuous⟩
  let q : C(square,↑(A ∪ B)) := ⟨inclusion subset_union_right ∘ R,(continuous_inclusion _).comp R.continuous⟩
  have ip : Injective p := (inclusion_injective (show A ⊆ A ∪ B from subset_union_left)).comp L.injective
  have iq : Injective q := (inclusion_injective (show B ⊆ A ∪ B from subset_union_right)).comp R.injective
  have : CompactSpace square := isCompact_iff_compactSpace.mp isCompact_square
  obtain ⟨H⟩ := homeomorph_of_two_pieces leftPlacement rightPlacement p q
    leftPlacement_injective rightPlacement_injective ip iq leftPlacement_or_rightPlacement (by
      intro z
      obtain hz | hz := z.property
      · exact Or.inl ⟨L.symm ⟨z.val,hz⟩,Subtype.ext (congrArg (fun v : A => v.val) (L.apply_symm_apply _))⟩
      · exact Or.inr ⟨R.symm ⟨z.val,hz⟩,Subtype.ext (congrArg (fun v : B => v.val) (R.apply_symm_apply _))⟩)
    (by
      intro x y
      rw [cross_side]
      constructor
      · rintro ⟨t,rfl,rfl⟩
        exact Subtype.ext ((hL t).trans (hR t).symm)
      · intro he
        have eq : (L x).val = (R y).val := congrArg (fun z : ↑(A ∪ B) => z.val) he
        let z : ↑(A ∩ B) := ⟨(L x).val, (L x).property,eq ▸ (R y).property⟩
        let t := c.symm z
        have ct : (c t).val = (L x).val := congrArg (fun w : ↑(A ∩ B) => w.val) (c.apply_symm_apply z)
        exact ⟨t,L.injective (Subtype.ext ((hL t).trans ct).symm),
          R.injective (Subtype.ext (((hR t).trans ct).trans eq).symm)⟩)
  exact ⟨squareDisk.symm.trans H⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions
