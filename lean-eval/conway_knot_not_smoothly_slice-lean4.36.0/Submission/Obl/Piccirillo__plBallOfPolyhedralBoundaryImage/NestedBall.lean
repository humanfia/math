-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/NestedBall.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereFilling
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RegionSurgery

open Set Filter Topology LeanEval.KnotTheory Geometry Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem CutPatches.swap {P Q A B W : Set R3} (h : CutPatches P Q A B W) : CutPatches Q P B A W :=
  ⟨h.right,h.left,fun _ hx => (h.rim ⟨hx.2,hx.1⟩).imp id (fun v => ⟨v.2,v.1⟩)⟩

theorem PlaneInterface.swap {q : Frame} {c : ℝ} {P Q W : Set R3} (h : PlaneInterface q c P Q W) :
    PlaneInterface q c Q P W := fun x hx =>
  let v := h x hx
  ⟨v.2.1,v.1,v.2.2.2,v.2.2.1⟩

/-- If the two capped PL balls are nested, the regular difference is itself a PL ball.
The disk absorbed by the outer ball is the free part of the inner sphere. -/
theorem nested_ball_of_agreement {P Q A B W : Set R3} (s r : AffineBasis (Fin 4) ℝ R3)
    (p : solid s ≃ₜ P) (hp : ChartFormulas p) (v : solid r ≃ₜ Q) (hv : ChartFormulas v)
    (K : Mesh) (hK : K.faces.Finite) (hsurf : Nonempty (ChartedSpace DiskPlane (A ∪ B : Set R3)))
    (hKS : K.space = A ∪ B) (h : CutPatches P Q A B W)
    (hi : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, y ∈ P ↔ y ∈ Q) (hn : P ⊆ Q) (hA : A ⊆ frontier P)
    (t : AffineBasis (Fin 3) ℝ DiskPlane) (d : convexHull ℝ (range t) ≃ₜ A) (hd : ChartFormulas d) :
    BoundsPLBall (A ∪ B) := by
  obtain ⟨pc,pr,_,_⟩ := intrinsic_ball_boundary s p (solid_formulas_iff.mp hp)
  obtain ⟨qc,qr,_,_⟩ := intrinsic_ball_boundary r v (solid_formulas_iff.mp hv)
  let R := closure (interior Q \ P)
  obtain ⟨rc,rr,rf,hu,hI⟩ := nested_cut_region_of_agreement pc qc pr qr h hi hn
  have hun : R ∪ P = Q := (union_comm R P).trans hu
  have hinter : R ∩ P = A := (inter_comm R P).trans hI
  let j := Homeomorph.setCongr hinter.symm
  have hj : ChartFormulas j := .of_ambient Formulas.id (fun _ => rfl)
  obtain ⟨e,_,hei,_⟩ := excise_along_disk rc rr K hK (hKS.trans rf.symm) (rf.symm ▸ hsurf)
    s p (solid_formulas_iff.mp hp) t (d.trans j) (hd.trans hj)
    (fun x hx => rf.symm.subset (Or.inl (hinter.subset hx))) (hinter.subset.trans hA)
  let k := Homeomorph.setCongr hun.symm
  have hk : ChartFormulas k := .of_ambient Formulas.id (fun _ => rfl)
  exact ⟨R,r,(v.trans k).trans e.symm,(hv.trans hk).trans (solid_formulas_iff.mpr hei),rf⟩

theorem nested_ball {P Q A B W : Set R3} (s r : AffineBasis (Fin 4) ℝ R3)
    (p : solid s ≃ₜ P) (hp : ChartFormulas p) (v : solid r ≃ₜ Q) (hv : ChartFormulas v)
    (K : Mesh) (hK : K.faces.Finite) (hsurf : Nonempty (ChartedSpace DiskPlane (A ∪ B : Set R3)))
    (hKS : K.space = A ∪ B) {q : Frame} {c : ℝ} (h : CutPatches P Q A B W)
    (hi : PlaneInterface q c P Q W) (hn : P ⊆ Q) (hA : A ⊆ frontier P)
    (t : AffineBasis (Fin 3) ℝ DiskPlane) (d : convexHull ℝ (range t) ≃ₜ A) (hd : ChartFormulas d) :
    BoundsPLBall (A ∪ B) := by
  have pr := (intrinsic_ball_boundary s p (solid_formulas_iff.mp hp)).2.1
  have qr := (intrinsic_ball_boundary r v (solid_formulas_iff.mp hv)).2.1
  exact nested_ball_of_agreement s r p hp v hv K hK hsurf hKS h
    (fun _ hx => hi.agree_of_subset pr qr hn hx) hn hA t d hd

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
