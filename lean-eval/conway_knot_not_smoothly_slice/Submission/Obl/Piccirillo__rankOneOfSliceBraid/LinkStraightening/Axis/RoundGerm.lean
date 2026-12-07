-- Namespace-preserving proof step from o154/x0408 at e87dc52 in this LOT tree.
-- Adapted from this LOT tree, o154/x0408 at 6be9a3b, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RoundGerm.lean.
import Submission.Lib.RoundTubeGeometry.Square
import Submission.Lib.LocalizedTubeMatch
import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct
import Submission.Obl.Piccirillo__smoothFillingOfRoundTorusBoundary
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.Subdivision

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric LeanEval.KnotTheory
open Submission.Lib.RoundTubeGeometry
open Submission.Lib.MarkedHandles (redCircle)
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
open scoped Topology ContDiff

theorem red_compact : IsCompact redCircle := by
  let f (z : Circle) := point ((z:ℂ),0)
  have eq : redCircle = range f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hb,hz⟩ := (red_iff x).mp hx
      refine ⟨⟨base x,by change dist (base x) 0 = 1; simpa using hb⟩,?_⟩
      change point (base x,0) = x
      rw [← hz,point_base]
    · rintro ⟨z,rfl⟩
      exact (red_iff _).mpr ⟨Circle.norm_coe z,rfl⟩
  exact eq ▸ isCompact_range (show Continuous f from point.continuous.comp (continuous_subtype_val.prodMk continuous_const))

/-- An embedding of a small closed round tube is a square-torus chart of
the same carrier after the common square-to-round change of coordinates. -/
private noncomputable def tubeChart {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (j : OpenPartialHomeomorph R3 R3) (dom : Tube r ⊆ j.source) : Chart univ where
  coord := (squareRound hr).trans j
  definedOn x hx := ⟨squareRound_source hr hr₁ hx, dom (squareRound_image hr hr₁ ▸ mem_image_of_mem _ hx)⟩
  inside := by
    rw [interior_univ]
    exact subset_univ _

private theorem chart_images {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (j : OpenPartialHomeomorph R3 R3) (dom : Tube r ⊆ j.source) :
    (tubeChart hr hr₁ j dom).carrier = j '' Tube r ∧ (tubeChart hr hr₁ j dom).mark = j '' redCircle := by
  change (j ∘ squareRound hr) '' tube = _ ∧ (j ∘ squareRound hr) '' core = _
  rw [image_comp,image_comp,squareRound_image hr hr₁,squareRound_core hr hr₁]
  exact ⟨rfl,rfl⟩

/-- A change of coordinates defined only near the round core can be
regularized by a target homeomorphism. Its support may be confined to any
given open neighborhood of that core. -/
theorem round_germ_of_products
    (products : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (j : OpenPartialHomeomorph R3 R3) (dom : redCircle ⊆ j.source)
    (mark : j '' redCircle = redCircle) {W : Set R3} (oW : IsOpen W) (inW : redCircle ⊆ W) :
    ∃ (T : R3 ≃ₜ R3) (q : OpenPartialHomeomorph R3 R3), SupportedIn T W ∧
      redCircle ⊆ q.source ∧ q.source ⊆ j.source ∧ q '' redCircle = redCircle ∧
      ContDiffOn ℝ ∞ q q.source ∧ ContDiffOn ℝ ∞ q.symm q.target ∧ EqOn (T ∘ j) q q.source := by
  let O := W ∩ (j.source ∩ j ⁻¹' W)
  have oO : IsOpen O := oW.inter (j.isOpen_inter_preimage oW)
  have inO : redCircle ⊆ O := fun x hx => ⟨inW hx,dom hx,inW (mark ▸ mem_image_of_mem j hx)⟩
  obtain ⟨δ,hδ,hroom⟩ := red_compact.exists_cthickening_subset_open oO inO
  let r := min δ 1/2
  have hr : 0 < r := half_pos (lt_min hδ one_pos)
  have hr₁ : r < 1 := by dsimp [r]; linarith [min_le_right δ 1]
  let Q := Tube r
  have sub : Q ⊆ O := (cthickening_mono (show r ≤ δ by dsimp [r]; linarith [min_le_left δ 1]) _).trans hroom
  have qdom : Q ⊆ j.source := fun _ hx => (sub hx).2.1
  let i := OpenPartialHomeomorph.refl R3
  let E := tubeChart hr hr₁ j qdom
  let F := tubeChart hr hr₁ i (subset_univ _)
  have e := chart_images hr hr₁ j qdom
  have f := chart_images hr hr₁ i (subset_univ _)
  have fc : F.carrier = Q := f.1.trans (image_id Q)
  have fm : F.mark = redCircle := f.2.trans (image_id redCircle)
  have qc := red_compact.cthickening (r := r)
  have qW : Q ⊆ W := fun _ hx => (sub hx).1
  obtain ⟨a,C,hC,CW,fix,ac⟩ := Submission.Lib.LocalizedTubeMatch.match_in_open products
    Submission.Piccirillo.slideAcrossTubeBoundaryProduct E F (e.2.trans (mark.trans fm.symm)) oW
    (e.1 ▸ image_subset_iff.mpr (fun x hx => (sub hx).2.2)) (fc ▸ qW)
  have aq : (a ∘ j) '' Q = Q := by rw [image_comp,← e.1,ac,fc]
  let w : Q ≃ₜ Q := (j.trans a.toOpenPartialHomeomorph).homeomorphOfImageSubsetSource
    (fun x hx => ⟨qdom hx,mem_univ _⟩) aq
  have wval (x : Q) : (w x).val = a (j x) := rfl
  obtain ⟨v,b,edge,bs,bi,bm,sb,sbi,agree⟩ := Submission.Piccirillo.smoothFillingOfRoundTorusBoundary
    r hr hr₁ Q rfl w.symm
  let d := w.symm.trans v.symm
  have bd (x : Q) (hx : x.val ∈ frontier Q) : d x = x :=
    v.symm_apply_eq.mpr (edge x hx).symm
  obtain ⟨u,act,ufix⟩ := Submission.Lib.TorusChartGluing.extend_fixed_region qc.isClosed d bd
  have bsrc (x : R3) (hx : x ∈ b.target) : b.symm x ∈ Q := interior_subset (bi (b.map_target hx))
  have target (x : R3) (hx : x ∈ b.target) : x ∈ Q := by
    let y : Q := ⟨b.symm x,bsrc x hx⟩
    have eq : (v y).val = x := (agree y (b.map_target hx)).trans (b.right_inv hx)
    exact eq ▸ (v y).property
  have bcore : b.symm '' redCircle = redCircle := by
    conv_lhs => rw [← bm]
    exact b.symm_image_image_of_subset_source bs
  refine ⟨a.trans u,b.symm,SupportedIn.trans ⟨C,hC,CW,fix⟩ ⟨Q,qc,qW,ufix⟩,
    ?_,fun x hx => qdom (target x hx),bcore,sbi,sb,?_⟩
  · rw [← bm]; exact image_subset_iff.mpr (fun x hx => b.map_source (bs hx))
  · intro x hx
    let y : Q := ⟨b.symm x,bsrc x hx⟩
    let z : Q := ⟨x,target x hx⟩
    have vz : v y = z := Subtype.ext ((agree y (b.map_target hx)).trans (b.right_inv hx))
    change u (a (j x)) = b.symm x
    rw [← wval z,act]
    exact congrArg Subtype.val (show d (w z) = y by
      change v.symm (w.symm (w z)) = y
      rw [w.symm_apply_apply,v.symm_apply_eq,vz])

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
